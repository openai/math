module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Console
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Project
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Basic

/-!
# Making the voice

The augmentation of tiny inertia gives exactly the passive coordinates.
The resulting wind presents the coinvariant action. This is the only
interface here to `Rows`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Module Submodule NumberField Away

namespace Compose

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands

variable {G K ι : Type} [Group G] [TopologicalSpace G] [Fintype ι]

section
variable [NormedField K]
variable (R : Rows G K) (I : Subgroup G)

abbrev band : Submodule K (R.ι → K) := aug (FRep.of R.act) I

def diff (g : G) (i : I) : R.ι → K := R.row (i.val*g) - R.row g

theorem diff_mem (g i) : diff R I g i ∈ band R I := by
  rw [diff,← R.act_row]
  exact diff_mem_aug (show i.val ∈ (I : Set G) from i.property) _

theorem span_diff : span K (Set.range (Function.uncurry (diff R I))) = band R I := by
  let W := span K (Set.range (Function.uncurry (diff R I)))
  refine le_antisymm (span_le.mpr (Set.range_subset_iff.mpr (fun _ ↦ diff_mem _ _ _ _))) ?_
  apply span_le.mpr
  rintro _ ⟨i,hi,x,rfl⟩
  suffices le : ⊤ ≤ W.comap (R.act i - LinearMap.id) from le (x := x) trivial
  rw [← R.span_row]
  apply span_le.mpr
  rintro _ ⟨g,rfl⟩
  change R.act i (R.row g) - R.row g ∈ W
  rw [R.act_row]
  exact subset_span ⟨(g,⟨i,hi⟩),rfl⟩

theorem band_le {W : Submodule K (R.ι → K)}
    (h : ∀ g i, diff R I g i ∈ W) : band R I ≤ W := by
  rw [← span_diff]
  exact span_le.mpr (Set.range_subset_iff.mpr fun _ ↦ h _ _)

theorem right_diff (h g i) : R.right h (diff R I g i) = diff R I (g*h) i := by
  simp [diff,R.right_row,mul_assoc]

theorem right_stable (h) : ∀ x ∈ band R I, R.right h x ∈ band R I := by
  suffices le : band R I ≤ (band R I).comap (R.right h) from fun _ hx ↦ le hx
  refine band_le _ _ (fun g i ↦ ?_)
  rw [mem_comap,right_diff]
  exact diff_mem _ _ _ _

variable {w : G} (norm : ∀ i ∈ I, w*i*w⁻¹ ∈ I)

include norm in
theorem act_stable : ∀ x ∈ band R I, R.act w x ∈ band R I := by
  suffices le : band R I ≤ (band R I).comap (R.act w) from fun _ hx ↦ le hx
  refine band_le _ _ (fun g i ↦ ?_)
  rw [mem_comap,diff,map_sub,R.act_row,R.act_row]
  simpa [diff,mul_assoc] using diff_mem R I (w*g) ⟨_,norm i i.property⟩

theorem transport_span {T : Type} [AddCommGroup T] [Module K T]
    {X : Type} {r : X → R.ι → K}
    (f : (R.ι → K) →ₗ[K] T) (span : Submodule.span K (Set.range r) = ⊤)
    (surj : Function.Surjective f) :
    Submodule.span K (Set.range (f ∘ r)) = ⊤ := by
  rw [Set.range_comp, ← map_span, span, Submodule.map_top, LinearMap.range_eq_top.mpr surj]

variable {R I} (P : Console (band R I) ι)

def wind : Rows.Shifts G K (active P.v) where
  row := P.proj ∘ R.row
  span_row := transport_span R _ R.span_row (fun x ↦ ⟨_,P.back _ x⟩)
  g := w
  act := P.focus (active P.v) (R.act w)
  act_row h := (P.focus_on (act_stable _ _ norm) (R.row h)).trans (by simp [R.act_row])
  right h := P.focus (active P.v) (R.right h)
  right_row g h := (P.focus_on (right_stable _ _ h) (R.row g)).trans (by simp [R.right_row])

theorem presents : Presents (FRep.of R.act) I w (wind norm P).act :=
  ⟨P.proj, fun x ↦ ⟨_,P.back _ x⟩, Submodule.ext fun _ ↦ P.proj_zero,
    fun x ↦ (P.focus_on (act_stable _ _ norm) x).symm⟩

variable [IsUltrametricDist K]

theorem norm_right (h x) :
    ‖P.focus (active P.v) (R.right h) x‖ = ‖x‖ := by
  obtain ⟨y,rfl⟩ : ∃ y, P.proj y = x := ⟨_, P.back _ x⟩
  refine (P.focus_le (R.norm_right h) _ _).antisymm ?_
  rw [P.focus_on (right_stable _ _ _)]
  have le := P.focus_le (R.norm_right h⁻¹) (active P.v) (P.proj (R.right h y))
  rwa [P.focus_on (right_stable _ _ _), ← End.mul_apply, ← R.right_mul, mul_inv_cancel,
    R.right_one, End.one_apply] at le

theorem primitive [Nontrivial (active P.v → K)] (g : G) :
    ‖P.proj (R.row g)‖ = 1 := by
  refine ((P.bound _ _).trans (R.norm_row _).le).antisymm ?_
  obtain ⟨x,hx⟩ := exists_ne (0 : active P.v → K)
  have pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have bd (i : R.ι) : ‖P.proj (Pi.basisFun K R.ι i)‖ ≤ ‖P.proj (R.row g)‖ := by
    conv_rhs => rw [← norm_right P (g⁻¹ * R.frame i)]
    rw [P.focus_on (right_stable _ _ _), R.right_row,mul_inv_cancel_left,R.row_frame]
  have le := norm_map_le_mul_of_basisFun P.proj (norm_nonneg _) bd (P.write _ x)
  rw [P.back,P.norm_write] at le
  exact le_of_mul_le_mul_right (by simpa) pos

theorem col_le (R : Rows G K) (g h) :
    ‖R.col g - R.col h‖ ≤ ‖R.row g - R.row h‖ := by
  rw [Rows.col,Rows.col,← map_sub]
  refine (R.norm_gram_le _).trans ?_
  rw [← R.norm_act g, ← R.norm_right h, map_sub,R.act_row,R.act_row,map_sub,
    R.right_row,R.right_row,mul_inv_cancel,one_mul,inv_mul_cancel_right,norm_sub_rev]

end

variable [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {E : Type} [Field E] [NumberField E] {S : Script G E}
variable {R : Rows G K} (c : Codec E K) (n : ∀ i ∈ S.I, S.w*i*S.w⁻¹ ∈ S.I)
  (P : Console (band R S.I) ι)

def voice : Voice S K ι where
  c := c
  v := P.v
  row := P.pan ∘ R.row
  col := P.dual ∘ R.col
  wind := wind n P

theorem voice_diff (g i) :
    (voice c n P).diff g i = P.read P.v (diff R S.I g i) := by
  rw [diff,map_sub]
  rfl

variable (tick : ∀ {g t}, S.tick g t → c.emb t = R.coeff g)
  (near : ∀ {d g h}, S.near d g h → ‖R.row g - R.row h‖ ≤ grain K d)

include tick near n

theorem voice_good [Nontrivial (active P.v → K)] : (voice c n P).Good where
  norm_row g := (P.iso _).trans (R.norm_row g)
  norm_col g := (P.norm_dual _).trans (R.norm_col g)
  span_row := transport_span R P.pan.toLinearMap R.span_row P.pan.surjective
  span_col := transport_span R P.dual.toLinearMap R.span_col P.dual.surjective
  tick h := (tick h).trans ((P.dot _ _).trans (R.dot ..)).symm
  col_close h := by
    change ‖P.dual _ - P.dual _‖ ≤ _
    rw [← map_sub,P.norm_dual]
    exact (col_le ..).trans (near h)
  row_left h a := by
    change ‖P.pan _ - P.pan _‖ ≤ _
    rw [← map_sub,P.iso, ← R.act_row, ← R.act_row, ← map_sub,R.norm_act]
    exact near h
  span_diff := by
    have e : Function.uncurry (voice c n P).diff =
        P.read P.v ∘ Function.uncurry (diff R S.I) :=
      funext fun _ ↦ voice_diff ..
    rw [e]
    change span K (Set.range (P.read P.v ∘ Function.uncurry (diff R S.I))) = ⊤
    rw [Set.range_comp,← map_span,span_diff]
    exact top_unique fun x _ ↦ ⟨_,P.mem x,P.back _ _⟩
  transport g := by
    refine ⟨_,P.passive_iso (right_stable _ _ g) (R.norm_right _),?_⟩
    intro i
    rw [voice_diff,voice_diff]
    change P.focus P.v (R.right g) (P.read P.v (diff R S.I 1 i)) = P.read P.v (diff R S.I g i)
    rw [P.focus_off _ (diff_mem _ _ _ _),right_diff,one_mul]
  shifts := ⟨fun g ↦ (primitive P g).le, norm_right P, P.focus_le (R.norm_act _) _⟩
  cut_row _ := rfl
  wind_g := rfl
  primitive := primitive P
  invariant {i} hi g := by
    change P.proj _ = P.proj _
    rw [← sub_eq_zero, ← map_sub,P.proj_zero]
    exact diff_mem R S.I g ⟨i,hi⟩

theorem sing (card : Fintype.card R.ι = Fintype.card ι) :
    ∃ V : Voice S K ι, V.c = c ∧ Presents (FRep.of R.act) S.I S.w V.wind.act ∧
      (Nontrivial (active V.v → K) → V.Good) := by
  obtain ⟨Q⟩ := Console.exists_console (band R S.I) card
  exact ⟨voice c n Q,rfl,presents n Q,
    fun _hi : Nontrivial (active Q.v → K) ↦ voice_good c n Q tick near⟩

end Compose
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
