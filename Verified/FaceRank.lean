module

public import Verified.Exhaust

/-! Dimension drop for constrained Voronoi faces and extension of a partial flag by one site. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Kepler.Text Kepler.Geom Edge

theorem rank_lt {S T : Set Space} (hs : S.Nonempty) (h : S ⊆ T)
    {x : Space} (hx : x ∈ T) (hn : x ∉ affineSpan ℝ S) : affDim S < affDim T := by
  have hl : vectorSpan ℝ S < vectorSpan ℝ T := by
    apply lt_of_le_of_ne (vectorSpan_mono ℝ h)
    intro he
    obtain ⟨p,hp⟩ := hs
    have he' := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (by simpa only [direction_affineSpan] using he)
      ⟨p,subset_affineSpan ℝ S hp⟩ (affineSpan_mono ℝ h)
    exact hn (he'.symm ▸ subset_affineSpan ℝ T hx)
  rw [affDim,affDim,ite_eq_right hs.ne_empty,ite_eq_right (Set.nonempty_of_mem hx).ne_empty]
  exact Int.ofNat_lt.mpr (Submodule.finrank_lt_finrank_of_lt hl)

theorem rank_one {T : Set Space} {p q : Space} (hp : p ∈ T) (hq : q ∈ T) (hn : p ≠ q) :
    0 < affDim T := by
  rw [← affDim_singleton p]
  refine rank_lt (Set.singleton_nonempty p) (Set.singleton_subset_iff.mpr hp) hq ?_
  intro h
  have hw := AffineSubspace.vsub_mem_direction h (subset_affineSpan ℝ {p} (mem_singleton p))
  rw [direction_affineSpan,vectorSpan_singleton] at hw
  exact hn (vsub_eq_zero_iff_eq.mp (show q -ᵥ p = (0:Space) from hw)).symm

theorem extend_flag {V : Set Space} {k : ℕ} {l : List Space} (hb : barV V k l) {v : Space}
    (h : voronoiNondg V (l ++ [v])) : barV V (k+1) (l ++ [v]) := by
  refine ⟨by simp [hb.1],?_⟩
  rintro t ⟨⟨w,he⟩,ht⟩
  have hi : t <+: l ++ [v] := ⟨w,he.symm⟩
  rcases List.prefix_or_prefix_of_prefix hi (List.prefix_append l [v]) with h'|h'
  · obtain ⟨y,hy⟩ := h'
    exact hb.2 t ⟨⟨y,hy.symm⟩,ht⟩
  · rcases eq_or_lt_of_le h'.length_le with he'|he'
    · rw [← h'.eq_of_length he']
      exact hb.2 _ ⟨⟨[],by simp⟩,by rw [hb.1];omega⟩
    · rwa [hi.eq_of_length_le (by simp;omega)]

theorem face_drop {V : Set Space} {l s : List Space} (hs : setOfList s ⊆ V)
    (hls : setOfList l ⊆ setOfList s) (hne : (voronoiList V s).Nonempty)
    {x u : Space} (hx : x ∈ voronoiList V l) (hu : u ∈ setOfList s)
    (hd : dist x (hdV s) ≠ dist x u) : affDim (voronoiList V s) < affDim (voronoiList V l) := by
  refine rank_lt hne ?_ hx ?_
  · intro y hy
    apply Set.mem_sInter.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact Set.mem_sInter.mp hy _ ⟨v,hls hv,rfl⟩
  · intro h
    exact hd (Set.mem_sInter.mp (AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS V s hs h)
      (bis (hdV s) u) ⟨u,hu,rfl⟩)

end Oler.KeplerLink
