module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Shave

/-!
# Extending from measurements on a single representative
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
  {v v' : I → Ribbon o S} {x : Qty} {b : ℚ} {p : S.FanMap} {A : I → Tokens} {m : I → Marker}

omit [GenericKit] [VelocityKit] in
lemma plus {α : Type*} [Lattice α] [Ranked α] {a b c : α} {u l r ε : ℝ}
    (h : 0 < u)
    (lft : rdist a b / u < l) (rgt : rdist b c / u < r) (sum : l+r ≤ ε) :
    rdist a c / u < ε := by
  refine lt_of_le_of_lt
    (div_le_div_of_nonneg_right (rdist_triangle a b c) h.le) ?_
  rw [add_div]
  exact (add_lt_add lft rgt).trans_le sum

lemma Digest.same (gas : Digest o l D r)
    (gate : P.Gate r K t f j) (be : Berth t f u d)
    (pay : (P.district D p).Paid d (fun _ => t) f j K v)
    (pay' : (P.district D p).Paid d (fun _ => t) f j K v')
    (tier : Tier d f 3 x A m) (live : XP.Live f (P.rate D K) x b) (pos : 0 < b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in U.f, rdist (v i b (glyph d A i)) (v' i b (glyph d A i)) /
      t.unit B.gears (glyph d A i) < ε := by
  classical
  obtain ⟨M,s,k,cut,good⟩ := pay.2
  let ks := fun z i => k z i b (glyph d A i)
  have wax := fun z => ((good tier live pos).2 z).2
  obtain ⟨R, h⟩ := gas gate be pay cut tier live pos ks wax _ (half_pos hε)
  obtain ⟨R', h'⟩ := gas gate be pay' cut tier live pos ks wax _ (half_pos hε)
  filter_upwards [h (R∪R') Finset.subset_union_left, h' (R∪R') Finset.subset_union_right]
    with i left right
  rw [rdist_comm] at left
  exact plus (t.unit_pos ..) left right (by linarith)

omit [VelocityKit] in
lemma Within.change {w : I → Sigils} {v v' : ∀ i, o.Cuts S (w i)} {ε δ η : ℝ}
    (h : Within U t turn v ε)
    (small : ∀ᶠ i in U.f, rdist (v i) (v' i) / t.unit B.gears (w i) < δ)
    (le : ε + δ ≤ η) :
    Within U t turn v' η := by
  filter_upwards [h, small] with i l r
  obtain ⟨g, l⟩ := l
  exact ⟨g, plus (t.unit_pos ..) l r le⟩

def Flip : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    {d : Deck U} {e : Deck V} {f : Face} {A B m n x fare} {a b : ℝ},
    f.Nonempty → Turnstile f x fare → a < b →
    d.Under f → d.Covers f → Tier d f 3 x A m →
    e.Under f → e.Covers f → Tier e f 3 x B n →
    (∀ᶠ i in U.f, fare (glyph d A i) < a) →
    ∀ᶠ j in V.f, fare (glyph e B j) < b

omit [GenericKit] [VelocityKit] in
private lemma shaved {d : Deck U} (v : d.Valid) :
    glyph (Shave.deck d f) A = glyph d A :=
  funext fun _ => Shave.hear v ..

omit [GenericKit] [VelocityKit] in
lemma Flip.change (sw : Flip)
    {J : Type} {V : UFrame J} {e : Deck V}
    {C n fare} {a b : ℝ}
    (ne : f.Nonempty) (turn : Turnstile f x fare) (lt : a < b)
    (v : d.Valid) (dn : d.Nonempty) (tier : Tier d f 3 x A m)
    (v' : e.Valid) (en : e.Nonempty) (tier' : Tier e f 3 x C n)
    (fee : ∀ᶠ i in U.f, fare (glyph d A i) < a) :
    ∀ᶠ j in V.f, fare (glyph e C j) < b := by
  have h := sw ne turn lt
    (Shave.under v dn ne) Shave.covers (Shave.tier v tier)
    (Shave.under v' en ne) Shave.covers (Shave.tier v' tier')
  rw [shaved v, shaved v'] at h
  exact h fee

omit [GenericKit] [VelocityKit] in
private lemma live_fee (ne : f.Nonempty) (a : ℚ) (ha : 0 < a)
    {c' : ℚ} (pos : 0 < b) (hi : b < c')
    (wide : ∀ i ∈ f, c'/a ≤ x i) (w : f.White x) :
    XP.Live f a x b := by
  refine ⟨w, pos.le, hi.le.trans ?_⟩
  obtain ⟨i, hi'⟩ := ne
  have nz := (div_pos (pos.trans hi) ha).le
  unfold XP.cap
  refine (div_le_iff₀' ha).mp ((wide i hi').trans ?_)
  exact Finset.single_le_sum (fun j hj => nz.trans (wide _ hj)) hi'

lemma aroma (gas : Digest o l D r) (sw : Flip)
    {op fare} (a : ℚ) (ha : 0 < a)
    (clear : P.Clear D r K t f j p op) (hon : Honest t turn op fare)
    (fair : Fair f a fare) (fr : Fragrant P D K t f j p turn) :
    Aroma P D K t f j p turn := by
  intro I U u d be
  refine ⟨_, clear.paid be, ?_⟩
  intro ε hε c c' hc hic n
  obtain ⟨δ, pos, ok⟩ := hon.bottom ε hε
  obtain ⟨η, hη, test⟩ := hon.top _ (half_pos pos)
  obtain ⟨x,b,wi,blo,bhi,live,J,V,u',e,v,C,k,be',pay',tier',w⟩ :=
    fr _ (half_pos hη) c c' hc hic (max n (c'/a))
  refine ⟨x,b,fun i hi => le_of_max_le_left (wi _ hi),blo,bhi,live,?_⟩
  intro A m tier
  have bp : 0 < b := hc.trans_lt blo
  have ne := clear.toCove.ne
  have turnstile : Turnstile f x (fare b) := fair (live_fee ne a ha bp bhi
    (fun i hi => le_of_max_le_right (wi i hi)) live.white) bp
  have fresh : Within V t turn (fun j => op b (glyph e C j)) η :=
    w.change (gas.same clear.toGate be' pay' (clear.paid be') tier' live bp _ (half_pos hη))
      (by linarith)
  have old : ∀ᶠ j in V.f, fare b (glyph e C j) < δ/2 := by
    filter_upwards [fresh] with j w
    obtain ⟨g,h⟩ := w
    exact test _ _ g h
  have now := sw.change ne turnstile (half_lt_self pos)
    be'.under.valid be'.under.nonempty tier' be.under.valid be.under.nonempty tier old
  filter_upwards [now] with i h
  exact ok _ _ h

end OAI.NumberTheory.Langlands.LatticeModifications.Anther
