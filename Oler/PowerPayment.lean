module

public import Oler.PowerLocal

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Local Local.Mesh Finset
open scoped ENNReal
variable {X Y : Finset Space} {k : Key} {z p : Space} {A : Set Space}

theorem patch_single (hp : p ∈ Y) (ha : MeasurableSet A) :
    (surface Y).real (A ∩ skin {p}) =
      π/4 * (μH[2] : Measure Space).real (A ∩ clear Y p) := by
  rw [skin_single,surface,surfaceMeasure,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity),measureReal_restrict_apply
      (ha.inter isClosed_sphere.measurableSet),Set.inter_assoc]
  exact congrArg _ (measureReal_congr (ae_eq_set_inter (by rfl) (clear_ae hp).symm))

theorem pay_local (hk : Valid Y k) (hx : Valid X k)
    (hb : body Y k = body X k) (hc : ∀ p ∈ k.1, clear Y p = clear X p)
    (Z : Set Space) (ha : MeasurableSet A) : pay Y k Z A = pay X k Z A := by
  have hd : co Y k = co X k := by
    funext p
    rw [co_local _ _ hk,co_local _ _ hx]
    simp only [omega,theta,fan,hb]
  have hm : mass Y k A = mass X k A := by simp only [mass,hd,hb]
  have hs : score Y k = score X k := by simp only [score,hd,hb]
  have hpatch (F : Set Space) (hf : MeasurableSet F) :
      (surface Y).real (F ∩ skin k.1) = (surface X).real (F ∩ skin k.1) := by
    by_cases hh : ∃ p, k.1 = {p}
    · obtain ⟨p,hp⟩ := hh
      have hmem : p ∈ k.1 := by simp [hp]
      rw [hp,patch_single (hk.data.1 hmem) hf,patch_single (hx.data.1 hmem) hf,hc p hmem]
    simp [skin_empty (not_exists.mp hh)]
  have harea : patchArea Y k = patchArea X k := by
    simpa [patchArea] using hpatch Set.univ MeasurableSet.univ
  simp only [pay,cellPay,edgePay,hm,hs,harea,patchMass,hpatch _ ha]

def Near (z : Space) (k : Key) := ∀ p ∈ k.1, dist p z ≤ 4

theorem Valid.edge_near (h : Valid Y k) {E} (he : E ∈ critical k.1) : Near (edgeMark E) k := by
  obtain ⟨hs,hc,_⟩ := mem_critical.mp he
  obtain ⟨p,q,hn,rfl⟩ := Finset.card_eq_two.mp hc
  have hp := hs (mem_insert_self ..)
  have hh : Valid Y ({p,q},none) :=
    ⟨hs.trans h.data.1,by simp,Finset.card_le_two,fun _ h₁ _ h₂ => h.data.2.2.2 _ (hs h₁) _ (hs h₂)⟩
  have he' : mark ({p,q},none) = edgeMark {p,q} := by
    change avg {p,q} = _
    rw [avg_pair hn,edgeMark,sum_pair hn]
  intro v hv
  have hpn := hh.near (show p ∈ ({p,q},(none:Option Space)).1 from mem_insert_self ..)
  rw [he'] at hpn
  have hr : R ≤ 1 := by unfold R; linarith [rho_bounds.2]
  linarith only [hr,h.near hv,h.near hp,hpn,dist_triangle v p (edgeMark {p,q}),
    dist_triangle_right v p (mark k)]

theorem Valid.off (h : Valid Y k) (hn : ¬ Near z k) (A : Set Space) :
    pay Y k {z} A = 0 := by
  have hm : mark k ≠ z := by
    intro he
    apply hn
    rw [← he]
    exact fun _ hp => (h.near hp).trans (by unfold R; linarith [rho_bounds.2])
  rw [pay,atom_eval _ (measurableSet_singleton _),ite_eq_right
    (show mark k ∉ ({z} : Set Space) from hm),mul_zero,zero_add]
  apply sum_eq_zero
  intro E he
  have hh : edgeMark E ≠ z := fun ht => hn (ht ▸ h.edge_near he)
  simp [atom_eval _ (measurableSet_singleton _),hh]

def localKeys (Y : Finset Space) (z : Space) := (keys Y).filter (Near z)

theorem marked_local (hy : UnitSet Y) (z : Space) (ha : MeasurableSet A) :
    (mesh Y hy).marked {z} A = ∑ k ∈ localKeys Y z, pay Y k {z} A := by
  rw [marked_eq hy (measurableSet_singleton _) ha]
  symm
  exact sum_subset (Finset.filter_subset ..) fun k hk hn =>
    ((mem_keys hy).mp hk).off (fun hh => hn (Finset.mem_filter.mpr ⟨hk,hh⟩)) _

def Agree (Y X : Finset Space) (z : Space) :=
  ∀ p, dist p z ≤ 8 → (p ∈ Y ↔ p ∈ X)

theorem Agree.symm (h : Agree Y X z) : Agree X Y z := fun p hp => (h p hp).symm

theorem Agree.sub (h : Agree Y X z) (hk : Valid Y k) (hn : Near z k) : k.1 ⊆ X :=
  fun p hp => (h p ((hn p hp).trans (by norm_num))).mp (hk.data.1 hp)

theorem Agree.far (h : Agree Y X z) (hn : Near z k) :
    ∀ p ∈ X, p ∉ Y → ∀ q ∈ k.1, 2*R < dist p q := by
  intro p hp hny q hq
  have hd : 8 < dist p z := lt_of_not_ge fun he => hny ((h _ he).mpr hp)
  have hr : R ≤ 1 := by unfold R; linarith [rho_bounds.2]
  linarith only [hd,hr,hn q hq,dist_triangle p q z]

theorem Agree.keys_sub (h : Agree Y X z) (hy : UnitSet Y) (hx : UnitSet X) :
    localKeys Y z ⊆ localKeys X z := by
  intro k hk
  obtain ⟨hk,hn⟩ := Finset.mem_filter.mp hk
  have hv := (mem_keys hy).mp hk
  exact Finset.mem_filter.mpr ⟨(mem_keys hx).mpr
    (hv.transfer (h.sub hv hn) (h.far hn)),hn⟩

theorem marked_agree (hy : UnitSet Y) (hx : UnitSet X) (h : Agree Y X z) :
    (mesh Y hy).marked {z} = (mesh X hx).marked {z} := by
  apply VectorMeasure.ext
  intro A ha
  have he := Finset.Subset.antisymm (h.keys_sub hy hx) (h.symm.keys_sub hx hy)
  rw [marked_local hy z ha,marked_local hx z ha,← he]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk,hn⟩ := Finset.mem_filter.mp hk
  have hv := (mem_keys hy).mp hk
  have hw := hv.transfer (h.sub hv hn) (h.far hn)
  refine pay_local hv hw (Set.Subset.antisymm (hv.body_mono hx (h.sub hv hn) (h.far hn))
    (hw.body_mono hy hv.data.1 (h.symm.far hn))) ?_ _ ha
  intro p hp
  exact Set.Subset.antisymm (clear_mono (fun q hq hnq => h.far hn q hq hnq p hp))
    (clear_mono (fun q hq hnq => h.symm.far hn q hq hnq p hp))

theorem remove (Y : Finset Space) (hy : UnitSet Y) (z p : Space) (_hp : p ∈ Y)
    (hd : (32:ℝ)/4 < dist p z) :
    (mesh Y hy).marked {z} =
      (mesh (Y.erase p) (Circular.unit_subset hy (Finset.erase_subset _ _))).marked {z} := by
  apply marked_agree
  intro q hq
  have hn : q ≠ p := by rintro rfl; linarith
  simp [hn]

end Oler.Power
