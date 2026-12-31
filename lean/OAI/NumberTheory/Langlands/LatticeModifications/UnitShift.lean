module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail
import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Relative
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Unit asymptotics with varying microscales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter _root_.Topology

namespace Gears

variable {T : Type*} (q : Gears) (A : Finset T) (d : ℕ) (chip : T → Chip)

lemma unit_sandwich (ne : A.Nonempty) (m : T → Micro) {r s : T → ℝ}
    (hr : ∀ t, 0 < r t) (hs : ∀ t, 0 < s t) :
    ∃ x ∈ A, q.unit d A r chip m / q.unit d A s chip m ≤ r x / s x := by
  obtain ⟨x,hx,maxi,e⟩ := q.exists_unit_eq d r chip m ne
  refine ⟨x,hx,(div_le_iff₀ (q.unit_pos _ _ _ _ fun t _ => hs t)).mpr ?_⟩
  let w := fun t => toLex ((chip t).speed (m t), q.boost d (s t) (chip t) (m t))
  obtain ⟨y,hy,g⟩ := A.exists_mem_eq_sup' ne w
  have cmp : w x ≤ w y := by rw [← g]; exact A.le_sup' w hx
  have b : q.boost d (s x) (chip x) (m x) ≤ q.boost d (s y) (chip y) (m y) := by
    rcases Prod.lex_iff.mp cmp with h|⟨_,h⟩
    · exact (h.not_ge (maxi y hy)).elim
    · exact h
  rw [e, unit, dite_eq_left ne, g, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (q.cost_pos ..).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (div_pos (hr x) (hs x)).le)
  unfold boost
  rw [← mul_assoc, div_mul_cancel₀ _ (hs x).ne']

lemma unit_squeeze {I : Type*} {L : Filter I} (m : I → T → Micro) {r s : I → T → ℝ}
    (hr : ∀ i t, 0 < r i t) (hs : ∀ i t, 0 < s i t)
    (h : ∀ x ∈ A, Tendsto (fun i => r i x / s i x) L (𝓝 1)) :
    Tendsto (fun i => q.unit d A (r i) chip (m i) / q.unit d A (s i) chip (m i)) L (𝓝 1) := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · simpa using (tendsto_const_nhds (x := (1:ℝ)))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have lo : ∀ᶠ i in L, ∀ x ∈ A, b < r i x / s i x :=
      A.eventually_all.mpr fun x hx => (h x hx).eventually (lt_mem_nhds hb)
    filter_upwards [lo] with i hi
    obtain ⟨x,hx,le⟩ := q.unit_sandwich A d chip ne (m i) (hs i) (hr i)
    exact lt_of_lt_of_le (hi x hx) (by
      rwa [← inv_div (s i x), ← inv_div (q.unit _ _ (s i) ..),
        inv_le_inv₀ (div_pos (hs i x) (hr i x))
          (div_pos (q.unit_pos _ _ _ _ fun x _ => hs i x) (q.unit_pos _ _ _ _ fun x _ => hr i x))])
  · intro b hb
    have hi : ∀ᶠ i in L, ∀ x ∈ A, r i x / s i x < b :=
      A.eventually_all.mpr fun x hx => (h x hx).eventually (gt_mem_nhds hb)
    filter_upwards [hi] with i hi
    obtain ⟨x,hx,le⟩ := q.unit_sandwich A d chip ne (m i) (hr i) (hs i)
    exact le.trans_lt (hi x hx)
end Gears

namespace Terrain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {f : Supply.Face} {T T' : I → Terrain l y}
  {t : Terrain l y} {A : Badges} (q : Gears)

lemma Climate.equal_units (a : Climate U f T t) (b : Climate U f T' t)
    (ha : A.face ⊆ f) (z : I → Badge → ℕ) :
    Tendsto (fun i => (T i).unit q (A.withZoom (z i)) /
      (T' i).unit q (A.withZoom (z i))) U.f (𝓝 1) := by
  simp only [unit_withZoom,Badges.unit,← Finset.prod_div_distrib]
  rw [← Finset.prod_const_one (s := A.slots)]
  refine tendsto_finsetProd _ fun _ _ =>
    q.unit_squeeze _ _ _ _ (fun _ => Schedule.ratio_pos _)
      (fun _ => Schedule.ratio_pos _) ?_
  intro x hx
  have hc : x.col ∈ f := ha (Finset.mem_image_of_mem _ (Finset.filter_subset _ _ hx))
  rw [← S.clock.vol_zero]
  apply Schedule.ratio_compare_lim
  simpa [Schedule.relative,sched] using (b.colors _ hc).sub (a.colors _ hc)

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
