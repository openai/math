module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Bouquet
import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Aroma

/-!
# Passing from cofinal widths to every width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anther

open Filigree Wall Supply KH Filter PIT Moray
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {I : Type} {U : UFrame I} {d : Deck U} {u : Face}
  {D : Daylight S} {r : Reservoir} {P : Pantry g}
  {W : WireSys B.N} {turn : W.Emb o.sys}
  {M : Type} {a b : ℚ} {x : Qty} {A : I → Tokens} {m : I → Marker}
  {φ : M → Fleck (fun _ : I => t.venue) j}
  {v : I → Ribbon o S} {k : M → I → Ribbon o S}

/-- Deletion oracle. Slightly exaggerated constant to allow slack. -/
def Trim (o : Outpost B) (l : S.Scope o.p) (D : Daylight S) : Prop :=
  ∀ {W : WireSys B.N} [W.Attained] {turn : W.Emb o.sys}
    {I : Type} {U : UFrame I} {d : Deck U}
    {y} {t : Terrain l y} {f a j M} {φ : M → Fleck (fun _ : I => t.venue) j}
    {v k} {x x' b A m},
    Bouquet D d t f a φ v k →
    Tier d f 3 x A m → x ≤ x' →
    XP.Live f a x b → XP.Live f a x' b → 0 < b →
      ∀ ε : ℝ, 0 < ε →
      (∀ {A'}, Tier d f 3 x' A' m → Within U t turn (pick v d A' b) ε) →
      Within U t turn (pick v d A b) (10*ε)

omit [GenericKit] [VelocityKit] in
private lemma width_goal (s : f.supports x) :
    ∃ n : ℚ, ∀ x' : Qty, f.supports x' → (∀ i ∈ f, n ≤ x' i) → x ≤ x' := by
  obtain ⟨n, hn⟩ := (f.finite_toSet.image x).bddAbove
  refine ⟨n, fun x' s' wi i => ?_⟩
  by_cases hi : i ∈ f
  · exact le_trans (hn ⟨_,hi,rfl⟩) (wi i hi)
  · rw [s _ hi, s' _ hi]

lemma Bouquet.low [W.Attained]
    (wax : WaxLeft o l D) (trim : Trim o l D)
    (h : Bouquet D d t f a φ v k)
    (co : Cofi d t f a turn v) : Low d t f a turn v := by
  intro x b A m tier live pos ε pe
  obtain ⟨n, hn⟩ := width_goal tier.width.supports
  obtain ⟨z, lo, err⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (h.left wax tier live pos _ (half_pos pe))
  have pos' : 0 < ε/20 := by positivity
  obtain ⟨x', c, wide, lt, gt, live', within⟩ :=
    co _ pos' _ b (le_max_left 0 z) (max_lt pos lo) n
  obtain ⟨pc, zc⟩ := max_lt_iff.mp lt
  have near := trim h tier (hn x' live'.white.supports wide)
    (live_left live pc gt.le) live' pc _ pos' within
  refine near.change (δ := ε/2) ?_ (by linarith)
  have lc : ∀ᶠ i in U.f,
      rdist (pick v d A b i) (pick v d A c i) / price o t d A i < ε/2 :=
    err ⟨zc, gt⟩
  filter_upwards [lc] with i hc
  rw [rdist_comm]
  exact hc

lemma down [Serre.Available.{0}] {c : Census}
    (fuel : Moray.Fuel D r c o l) (gas : Digest o l D r)
    (wax : WaxLeft o l D) (trim : Trim o l D) :
    Down o l D r := by
  intro W _ I U d g P y t K f j p u turn v gate aroma be pay
  obtain ⟨v', pay', co⟩ := aroma be
  obtain ⟨_,_,_,h⟩ := bouquet fuel gas gate be pay'
  intro x b A m tier live pos ε pe
  exact (h.low wax trim co tier live pos _ (half_pos pe)).change
    (gas.same gate be pay' pay tier live pos _ (half_pos pe)) (by linarith)

end OAI.NumberTheory.Langlands.LatticeModifications.Anther
