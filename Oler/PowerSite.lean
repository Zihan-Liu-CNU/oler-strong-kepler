module

public import Oler.PowerMesh

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Rays Local Local.Mesh Finset
variable {Y : Finset Space} {p q x : Space}

theorem site_fan (hy : UnitSet Y) (hp : p ∈ Y) :
    germ p (region Y {p}) =ᵐ[volume] direction ⁻¹' sky Y p ∩ ball (0:Space) 1 := by
  have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hs : ∀ᵐ x : Space ∂volume, ‖x‖ ≠ 1 := by
    rw [ae_iff]
    have he : {x : Space | ¬ ‖x‖ ≠ 1} = sphere (0:Space) 1 := by ext; simp
    rw [he,Measure.addHaar_sphere]
  filter_upwards [hn,hs] with x hx hx'
  constructor
  · rintro ⟨hb,t,ht,hy'⟩
    have hne : t • x + p ≠ p := fun he =>
      smul_ne_zero ht.ne' hx (add_right_cancel (he.trans (zero_add p).symm))
    have ht' := (ray_forward hy' hne).2
    rw [add_sub_cancel_right,direction_smul _ ht] at ht'
    exact ⟨ht',by rw [mem_ball,dist_zero_right]; exact hb.lt_of_ne hx'⟩
  · rintro ⟨hd,hb⟩
    rw [mem_ball,dist_zero_right] at hb
    refine ⟨hb.le,R,Rpos,ray_reverse hy hp ?_ ?_⟩
    · rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos Rpos]
      exact (mul_lt_mul_of_pos_left hb Rpos).trans_eq (mul_one _)
    · rw [add_sub_cancel_right,direction_smul _ Rpos]
      exact hd

theorem omega_one (hy : UnitSet Y) (hp : p ∈ Y) : omega Y ({p},none) p = star Y p := by
  rw [omega,fan,ite_eq_left (show ({p} : Finset Space) ⊆ ({p},(none : Option Space)).1
    from Finset.Subset.refl _)]
  change 3 * volume.real (germ p (region Y {p})) = _
  rw [measureReal_congr (site_fan hy hp),star,angular_real (sky_meas ..)]
  field_simp

def co (Y : Finset Space) (k : Key) (p : Space) :=
  (1+12*b)/(4*π)*omega Y k p - b/(2*π)*(∑ q ∈ Y.erase p,theta Y k p q * value p q)

theorem co_zero {k : Key} (Y : Finset Space) (hp : p ∉ k.1) : co Y k p = 0 := by
  simp [co,omega_zero Y hp,theta_zero Y hp]

theorem co_local (Y : Finset Space) (k : Key) (hk : Valid Y k) (p : Space) :
    co Y k p = (1+12*b)/(4*π)*omega Y k p -
      b/(2*π)*(∑ q ∈ k.1.erase p,theta Y k p q * value p q) := by
  unfold co
  congr 2
  symm
  apply Finset.sum_subset (Finset.erase_subset_erase p hk.data.1)
  intro q hq hn
  have h : q ∉ k.1 := fun hh => hn (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1,hh⟩)
  rw [theta_symm,theta_zero Y h,zero_mul]

theorem co_sum {k : Key} (hk : Valid Y k) :
    ∑ p ∈ Y, co Y k p = ∑ p ∈ k.1, co Y k p :=
  (sum_subset hk.data.1 (fun _ _ h => co_zero Y h)).symm

theorem area_eq (hy : UnitSet Y) (i : Fin (keys Y).card) :
    (mesh Y hy).area i = (surface Y).real (skin (idx Y i).1) := by
  rw [area,Pieces.part,part_total]
  rfl

theorem site_id (hy : UnitSet Y) (i : Fin (keys Y).card) (hi : idx Y i = ({p},none)) :
    (mesh Y hy).CellIdentification Marchal.hminus i := by
  have hk : Valid Y ({p},none) := hi ▸ idx_valid hy i
  have hp := hk.data.1 (show p ∈ ({p},(none : Option Space)).1 from mem_singleton_self _)
  left
  rw [area_eq]
  change critical (idx Y i).1 = ∅ ∧ volume.real (body Y (idx Y i)) = _ ∧
    (∑ p ∈ Y, co Y (idx Y i) p) = _
  rw [hi,co_sum hk]
  refine ⟨?_,one_volume hy hp,?_⟩
  · apply Finset.eq_empty_of_forall_notMem
    intro E he
    obtain ⟨h₁,h₂,_⟩ := mem_critical.mp he
    have hh := Finset.card_le_card h₁
    simp [h₂] at hh
  · rw [sum_singleton,co_local Y _ hk,omega_one hy hp,one_angle hp]
    simp

end Oler.Power
