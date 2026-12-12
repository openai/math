module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightUltra
public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightShort

/-!
# Vertical estimate for packet sector responses

Evaluate in the Gauss algebra. To lift a probe to a trace of an
ε-polynomial, pair packets over the polynomial ring (the dual packet
uses reversed coefficient order), and take residue. At any Cloud
event, inserting shift actions on both packets does not change this
pairing, provided the panel settings are also ticked. The latter
encodes just the cancellation of the two readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves RCost L Deep
open scoped Matrix Kronecker Polynomial PowerSeries

variable {T F U Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh]
  {C : Core T F} {p m l : ℕ} [Fact p.Prime] {s t : Shape}

namespace VerticalProbe

open Rat.AbsoluteValue
open scoped LaurentSeries

section

variable {L : Line ℚ} (h : PX.DecaysLine p L)

def graph : AlgRel ℚ ℚ⟦X⟧ (PX.K p) where
  rel a b := (PX.evalRel h).rel a b
  add := fun f g => by rw [map_add]; exact (PX.evalRel h).add f g
  mul := fun f g => by rw [map_mul]; exact (PX.evalRel h).mul f g
  algebraMap x := by
    convert (PX.evalRel h).algebraMap (algebraMap ℚ L.R x) using 1
    · rw [← RingHom.comp_apply, ← RingHom.comp_apply]; exact DFunLike.congr_fun (Subsingleton.elim _ _) x
    · rw [← RingHom.comp_apply]; exact DFunLike.congr_fun (Subsingleton.elim _ _) x

variable (p L) in
abbrev poly : ℚ[X] →+* PX.K p :=
  (algebraMap L.R _).comp (algebraMap _ _)

lemma graph_poly (a : ℚ[X]) : (graph h).rel a (poly p L a) := by
  change (PX.evalRel h).rel ((a : ℚ⟦X⟧) : ℚ⸨X⸩) _
  have e := (PX.evalRel h).algebraMap (algebraMap ℚ[X] L.R a)
  rw [L.cusp_poly] at e
  exact e

lemma coeff_bound {a b} (hg : (graph h).rel a b) (i : ℕ) :
    padic p (PowerSeries.coeff i a) ≤ ‖b‖ := by
  rw [← hg.2]
  simpa using (PX.norm_eval_le_iff hg.1).mp le_rfl (i : ℤ)

variable {A : Cover L}

lemma tensor_mul (K : Type) [CommRing K] [Algebra L.R K]
    (fr : A.Frame Sh) (x : TensorProduct L.R K A) (j : Sh) :
    let i := Algebra.TensorProduct.includeRight (R := L.R) (A := K) (B := A)
    ∑ s, Algebra.leftMulMatrix (fr.toBasis.baseChange K) x s j • i (fr s) = x * i (fr j) := by
  simpa [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply] using
    (fr.toBasis.baseChange K).sum_repr (x * (fr.toBasis.baseChange K) j)

lemma shift_pair {R I J : Type} [CommRing R] [Fintype J] [DecidableEq J]
    (ρ : Unipotent I J) (x : I → R) (v u : J → R) :
    (ρ.dual.atX x *ᵥ v) ⬝ᵥ (ρ.atX x *ᵥ u) = v ⬝ᵥ u := by
  rw [← Matrix.vecMul_transpose, ρ.transpose_dual, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← ρ.add, neg_add_cancel, ρ.zero, Matrix.one_mulVec]

lemma dot_map {R S J : Type} [CommRing R] [CommRing S] [Fintype J]
    (f : R →+* S) (v u : J → R) :
    f (v ⬝ᵥ u) = (f ∘ v) ⬝ᵥ (f ∘ u) := by simp [dotProduct]

variable [NeZero l]

omit [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U] in
lemma trace_lift (g : Cloud p l A (F ⊕ U)) {c : ℕ}
    (tr : g.Traces c)
    {y : PX.H p A} (z : (PX.H p A)[X]) (ey : z.coeff (l-1) = y)
    {a : ℚ⟦X⟧} (hg : (graph h).rel a (Algebra.trace (PX.K p) _ y))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ ω, ‖g.ev ω z‖ ≤ B) (i) :
    padic p (PowerSeries.coeff i a) ≤ c * B := by
  refine (coeff_bound h hg i).trans ?_
  rw [← ey]
  exact tr z B hB hb _ (Nat.sub_lt (NeZero.pos _) (by decide))

include h
omit [Fintype Sh] [DecidableEq Sh] in
lemma pair_bound
    (fr : A.Frame Sh) (g : Cloud p l A (F ⊕ U)) {c : ℕ} (tr : g.Traces c)
    {H : ℝ} {v u : s.pack F U l → A}
    (hv : Dual g H s v) (hu : Primal g H s u) (i : ℕ) :
    padic p ((pair v u).coeff i) ≤ c := by
  have hg := graph_poly h (pair v u)
  rw [change_pair fr (IsChange.tensor L.R (PX.K p) A) (fun _ => rfl)
    v u hv.regular hu.regular] at hg
  rw [← Polynomial.coeff_coe, ← mul_one (c : ℝ)]
  refine trace_lift h g tr
    (Eps.packet (Eps.reverse (PX.ι p A ∘ v)) ⬝ᵥ Eps.packet (PX.ι p A ∘ u)) ?_ hg
    zero_le_one ?_ i
  · simp only [Eps.coeff_residue, Eps.coeff_packet]
    rfl
  · intro ω
    rw [dot_map, ← shift_pair (s.shift F U) (g.shift ω)]
    exact ultra_sum zero_le_one fun j => unit_left (hv.val ω j) (hu.val ω j)

end

abbrev rdG (C : Core T F) (p : ℕ) [Fact p.Prime] (i) := PX.eval p (C.rd i)
abbrev wdG (C : Core T F) (p : ℕ) [Fact p.Prime] (i) := PX.eval p (C.wd i)

variable (W : Warp T U) (M : Panel T F s t)
  (n : ℕ) (tag : Tag C p m) (fr : tag.A.Frame Sh)
  (v : t.pack F U l → tag.A) (u : s.pack F U l → tag.A) (r : ZMod (p^m))

abbrev jHat := PX.evalCusp p (tag.mark.J r)

local notation "H" => PX.H p tag.A
local notation "ι" => algebraMap (PX.K p) H
local notation "τ" => PX.ι p tag.A

def deckH : Deck F U H :=
  W.deck tag.b (algebraMap ℚ _)
    (ι ∘ rdG C p) (ι ∘ wdG C p) (algebraMap ℚ H (lvl r))

def lift : H[X] :=
  Polynomial.C (jHat tag r) *
    (Eps.packet (Eps.reverse (τ ∘ v)) ⬝ᵥ
      M.piece ((deckH W tag r).poly W.r) n *ᵥ Eps.packet (τ ∘ u))

omit [DecidableEq U] in
lemma graph_lift [MatricesTheorem]
    (dec : Decaying p C)
    (jd : PX.DecaysCusp p (tag.mark.J r))
    (hv : ∀ j, v j ∈ tag.A.reg) (hu : ∀ i, u i ∈ tag.A.reg) :
    (graph dec.line).rel (response W M n tag fr v u r)
      (Algebra.trace (PX.K p) H ((lift W M n tag v u r).coeff (l-1))) := by
  have hD (i j) : (graph dec.line).rel (tag.mark.D fr r i j)
      (Algebra.leftMulMatrix (fr.toBasis.baseChange (PX.K p)) (jHat tag r) i j) := by
    change (PX.evalRel dec.line).rel ((tag.mark.D fr r).map (HahnSeries.ofPowerSeries ℤ ℚ) i j) _
    rw [(MatricesTheorem.regular tag.mark fr).coe_D]
    exact (PX.evalRel dec.line).leftMulMatrix fr.toBasis (jd.rel dec.line) i j
  have h := response_rel W M n tag fr v u r (graph dec.line) (graph_poly dec.line)
    hD (rd := rdG C p) (fun i => ⟨dec.rd i, rfl⟩)
    (wd := wdG C p) (fun i => ⟨dec.wd i, rfl⟩)
  rw [probe_trace _ _ _ _ _ _ (IsChange.tensor C.line.R (PX.K p) tag.A)
    (fun _ => rfl) hv hu _ (tensor_mul _ fr (jHat tag r)), map_tile] at h
  rw [lift, Polynomial.coeff_C_mul, Eps.coeff_through]
  exact h

variable (g : Cloud p l tag.A (F ⊕ U)) (ω : g.Event)

def atShift : Settings F U g.R :=
  Settings.tick (g.ev ω ∘ (deckH W tag r).poly W.r) (g.shift ω)

lemma eval_lift (fits : s.Fits t) :
    g.ev ω (lift W M n tag v u r) =
      g.ev ω (Polynomial.C (jHat tag r)) *
        (g.value (t.shift F U).dual (Eps.reverse (τ ∘ v)) ω ⬝ᵥ
          M.piece (atShift W tag r g ω) n *ᵥ
            g.value (s.shift F U) (τ ∘ u) ω) := by
  have aux (Z : Matrix (t.rows F U) (s.rows F U) H[X]) (x) :
      g.ev ω ∘ (Z *ᵥ x) = Z.map (g.ev ω) *ᵥ (g.ev ω ∘ x) := funext ((g.ev ω).map_mulVec Z x)
  rw [lift, map_mul, dot_map, aux, Panel.map_piece,
    ← shift_pair (t.shift F U) (g.shift ω), Matrix.mulVec_mulVec,
    M.shift_piece _ _ _ fits, ← Matrix.mulVec_mulVec]
  rfl

/-- A bound determined by base data, warp slopes and the Cloud cost; no
dependence on packet level. -/
structure Safe (C : Core T F) (p : ℕ) [Fact p.Prime] (W : Warp T U)
    (c : ℕ) (B : ℝ) : Prop where
  one : 1 ≤ B
  rd (i) : ‖rdG C p i‖ ≤ B
  wd (i) : ‖wdG C p i‖ ≤ B
  slope (i j) : ‖algebraMap ℚ (PX.K p) (W.slopes i j)‖ ≤ B
  cost : c ≤ B

variable {c : ℕ} {B : ℝ}

omit [DecidableEq U] in
lemma atShift_bound (safe : Safe C p W c B)
    (h : ‖tag.reading W g ω + algebraMap ℚ g.R (lvl r)‖ ≤ c) (k) :
    ‖atShift W tag r g ω k‖ ≤ B^2 := by
  let e := (g.ev ω).comp Polynomial.C
  rw [atShift, Deck.subs, ← Function.comp_assoc]
  change ‖Settings.tick (Deck.turn (e ∘ deckH _ _ _) _ _) _ _‖ ≤ _
  rw [deckH, W.map_deck _ _ e (algebraMap ℚ g.R), ← RingHom.comp_apply,
    Subsingleton.elim (e.comp _) (algebraMap ℚ g.R)]
  refine tick_bound safe.one W _ _ _ (rd := g.scalar ω ∘ rdG C p)
    (wd := g.scalar ω ∘ wdG C p)
    (fun i => by simpa using safe.rd i) (fun i => by simpa using safe.wd i)
    ?_ _ _ (h.trans safe.cost) k
  intro i j
  rw [Subsingleton.elim (algebraMap ℚ g.R) ((g.scalar ω).comp (algebraMap ℚ _)),
    RingHom.comp_apply, g.norm_scalar_apply]
  exact safe.slope i j

lemma response_bound [MatricesTheorem] [NeZero l]
    (dec : Decaying p C)
    (safe : Safe C p W c B) (tr : g.Traces c) (can : tag.Cancels W g c)
    (fits : s.Fits t) {a : ℝ} (hv : Dual g a t v) (hu : Primal g a s u) (i : ℕ) :
    padic p (PowerSeries.coeff i (response W M n tag fr v u r)) ≤ c * B^(4*s.d*2) := by
  have hB := pow_nonneg (zero_le_one.trans safe.one) (4*s.d*2)
  refine trace_lift dec.line g tr _ rfl (graph_lift W M n tag fr v u r
    dec (can.decays r) hv.regular hu.regular) hB (fun ω => ?_) i
  rw [eval_lift _ _ _ _ _ _ _ _ _ fits]
  obtain ⟨q,hj,hq⟩ := can.cancels ω
  rw [jHat, hj]
  split
  · subst q
    rw [one_mul]
    exact ultra_sum hB fun j => unit_left (hv.val ω j)
      (ultra_sum hB fun k => unit_right
        (piece_bound safe.one M (atShift_bound W tag r g ω safe hq) n j k) (hu.val ω k))
  · simpa using hB

omit [DecidableEq U] in
lemma exists_safe (C : Core T F) (p : ℕ) [Fact p.Prime] (W : Warp T U) (c : ℕ) :
    ∃ B, Safe C p W c B := by
  obtain ⟨B,h⟩ := Finite.exists_le (fun
    | (none : Option ((F ⊕ T) ⊕ F ⊕ (T × U))) => max 1 (c : ℝ)
    | some (.inl i) => ‖rdG C p i‖
    | some (.inr (.inl i)) => ‖wdG C p i‖
    | some (.inr (.inr (i,j))) => ‖algebraMap ℚ (PX.K p) (W.slopes i j)‖)
  exact ⟨B, (le_max_left ..).trans (h none),
    fun i => h (some (.inl i)), fun i => h (some (.inr (.inl i))),
    fun i j => h (some (.inr (.inr (i,j)))), (le_max_right ..).trans (h none)⟩

end VerticalProbe

end OAI.NumberTheory.Transcendence.MumfordTate.B
