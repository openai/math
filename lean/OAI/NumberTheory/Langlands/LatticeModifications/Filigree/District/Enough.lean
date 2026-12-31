module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Manna

/-!
Fulfillment of KH fiscal claims once the mint roster has been paid for.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter Supply PIT KH
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}

variable {g : Rise l Unit} {a : District g} {D : Daylight S} {H : Legend.Patch l}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape} {T : I → Terrain l y}
  {d : Deck U} {j : ℕ} {F' f : Face} {K : Set S.clock.Color}
  {x : Qty} {b : ℚ} {A : I → Tokens} {n : I → Marker}

namespace District

section

omit [Serre.Available] [VelocityKit]

structure Enough (a : District g) (U : UFrame I) (T : I → Terrain l y)
    (b : ℚ) {M : Type} {w : I → Sigils}
    (v : ∀ i, o.Cuts S (w i)) (k : M → ∀ i, o.Cuts S (w i)) : Prop where
  plenty : a.Plentiful U T b k
  balanced : a.Balanced U T b v
  includes (m) : ∀ᶠ i in U.f, k m i ≤ v i

namespace Enough

variable {M : Type} {w : I → Sigils} {v : ∀ i, o.Cuts S (w i)}
  {k : M → ∀ i, o.Cuts S (w i)}

lemma sup_le (h : a.Enough U T b v k) (R : Finset M) :
    ∀ᶠ i in U.f, R.sup (fun m => k m i) ≤ v i := by
  simp only [Finset.sup_le_iff]
  have : ∀ᶠ i in U.f, ∀ m : R, k m i ≤ v i :=
    eventually_all.mpr fun m => h.includes m
  exact this.mono fun _ H m hm => H ⟨m,hm⟩

lemma dense (h : a.Enough U T b v k) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : Finset M, ∀ᶠ i in U.f,
      gap (v i) (R.sup fun m => k m i) ≤ ε * (T i).unit B.gears (w i) := by
  obtain ⟨R,hR⟩ := h.plenty _ (half_pos hε)
  use R
  filter_upwards [hR, h.balanced _ (half_pos hε), h.sup_le R] with i lo hi s
  rw [gap_eq,sup_eq_left.mpr s]
  linarith

lemma rank (h : a.Enough U T b v k) :
    Tendsto (fun i => rk (v i) / (T i).unit B.gears (w i) -
      a.rent ((T i).sched.pigment (w i).forget) b) U.f (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := h.plenty _ (half_pos hε)
  filter_upwards [hR, h.balanced _ (half_pos hε), h.sup_le R] with i lo hi s
  have pu := (T i).unit_pos B.gears (w i)
  have d₁ := (le_div_iff₀ pu).mpr (lo.trans (rk_mono s))
  have d₂ := (div_le_iff₀ pu).mpr hi
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

lemma compare {a' : District g} {M' : Type} {v' : ∀ i, o.Cuts S (w i)}
    {k' : M' → ∀ i, o.Cuts S (w i)}
    (h : a.Enough U T b v k) (h' : a'.Enough U T b v' k')
    (mix : ∀ (R : Finset M) (R' : Finset M'),
      a'.Balanced U T b (fun i =>
        R.sup (fun m => k m i) ⊔ R'.sup (fun m => k' m i))) :
    Tendsto (fun i => gap (v i) (v' i) / (T i).unit B.gears (w i)) U.f (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / 4 := by positivity
  obtain ⟨R,hR⟩ := h.dense _ hp
  obtain ⟨R',hR'⟩ := h'.plenty _ hp
  filter_upwards [hR,hR',h'.sup_le R',mix R R' _ hp] with i d lo sub hi
  have pu := (T i).unit_pos B.gears (w i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (gap_nonneg ..) pu.le),
    div_lt_iff₀ pu]
  calc
    _ ≤ _ := gap_triangle (v i) (R.sup fun m => k m i) (v' i)
    _ ≤ _ := add_le_add d (gap_anti_right sub _)
    _ < _ := by
      rw [gap_eq]
      linarith [mul_pos hp pu]

end Enough

end

variable {v : I → Ribbon o S} {M : Type} {s : Coffer g M}
  {k : M × Lift → I → Ribbon o S}

structure Redeemed (a : District g) (H : Legend.Patch l)
    (d : Deck U) (T : I → Terrain l y) (f : Face) (j : ℕ)
    (K : Set S.clock.Color) (v : I → Ribbon o S)
    (s : Coffer g M) (k : M × Lift → I → Ribbon o S)
    (b : ℚ) (w : I → Sigils) : Prop where
  enough : a.Enough U T b (fun i => v i b (w i)) (fun m i => k m i b (w i))
  wax m : WaxYears d T ((s.mint m).fleck T j) b (fun i => k m i b (w i))
  captures {P} {gall : Gallery P} : a.Shows H gall →
    ∀ t, Capturing (a.site gall t) d T f j (a.rate K) v b w

lemma Redeemed.secured {w} (h : a.Redeemed H d T f j K v s k b w)
    {P} {gall : Gallery P} (sh : a.Shows H gall) (t) :
    Secured (a.site gall t) d T f j (a.rate K) v
      (fun m => (s.mint m).fleck T j) k b w :=
  ⟨h.enough.rank,h.enough.includes,h.enough.dense,h.wax,h.captures sh t⟩

lemma Paid.redeemed (h : a.Paid d T f j K v) (ab : Abundant o D H)
    (hc : Campaign a D H d T F' f j K) :
    ∃ (M : Type) (s : Coffer g M) (k : M × Lift → I → Ribbon o S),
      a.Cut s ∧
      ∀ {x b A n}, Tier d f 3 x A n → XP.Live f (a.rate K) x b → 0 < b →
        a.Redeemed H d T f j K v s k b (glyph d A) := by
  obtain ⟨M,s,k,cut,ob⟩ := h.2
  refine ⟨M,s,k,cut,?_⟩
  intro x b A n tier live pos
  obtain ⟨bal,mints⟩ := ob tier live pos
  obtain ⟨lo,cap⟩ := ab hc s cut tier live pos
    (fun m i => k m i b (glyph d A i)) (fun m => (mints m).2)
  exact ⟨⟨lo,bal, fun m => (mints m).1⟩, fun m => (mints m).2,
    cap v (fun m => (mints m).1)⟩

lemma Paid.fief (h : a.Paid d T f j K v) (ab : Abundant o D H)
    (hc : Campaign a D H d T F' f j K)
    {P} {gall : Gallery P} (sh : a.Shows H gall) (t) :
    Fief D (a.site gall t) d T f j (a.rate K) v 3 := by
  obtain ⟨M,s,k,cut,sec⟩ := h.redeemed ab hc
  have hp := hc.sound.pos K
  refine ⟨hp,hc.host.slots,hc.host.ord hc.sound.ordinary, h.1,
    ⟨K,hc.host.belt.1, ?_,hc.host.colors⟩,
    M × Lift, (fun m => (s.mint m).fleck T j), k, ?_, ?_⟩
  · apply (sh.pays hc.host.belt t).mono (Set.Subset.refl K)
    exact_mod_cast (show a.rate K ≤ 8*a.rate K by linarith)
  · exact hc.morning cut hp (by linarith)
  · intro _ _ _ _ live pos tier
    exact (sec tier live pos).secured sh t

end District

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
