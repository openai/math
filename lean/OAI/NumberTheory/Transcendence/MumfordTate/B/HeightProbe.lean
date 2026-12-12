module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.Cost
public import OAI.NumberTheory.Transcendence.Curves.RCost.Pair

/-!
# Probing packet sectors

The raw cusp height scalar in the R-cost estimate is a sum, over
labels, of probe responses. Each response can be evaluated through a
convergence relation, and computed after splitting or via trace.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves RCost L Deep
open scoped Matrix Kronecker Polynomial PowerSeries

section

variable {L : Line ℚ} {A : Cover L}
  {Sh P Q R : Type} [Fintype Sh] [Fintype P] [Fintype Q] [CommRing R]
  (fr : A.Frame Sh) (v : Q → A) (u : P → A)
  (σ : ℚ[X] →+* R) (D : Matrix Sh Sh R) (H : Matrix Q P R)

def probe : R :=
  readAt fr v u σ ((D ⊗ₖ H).submatrix Prod.fst Prod.fst) () ()

lemma probe_trace
    {B : Type} [CommRing B] [Algebra R B] {τ : L.R →+* R} {ι : A →+* B}
    (h : IsChange τ ι) (hs : ∀ a, τ (algebraMap _ _ a) = σ a)
    (hv : ∀ j, v j ∈ A.reg) (hu : ∀ i, u i ∈ A.reg)
    (r : B)
    (hD : ∀ t, ∑ s, D s t • ι (fr s) = r * ι (fr t)) :
    probe fr v u σ D H =
      Algebra.trace R B (r * ((ι ∘ v) ⬝ᵥ ((H.map (algebraMap R B)) *ᵥ (ι ∘ u)))) := by
  rw [probe, readAt_trace _ h hs _ _ hv hu _ (r • H.map _)]
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Function.comp_apply,
      Matrix.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
  · intro j t i
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
    rw [mul_comm r, mul_assoc, ← hD, ← Algebra.smul_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [← mul_smul, mul_comm]

lemma probe_split
    {ι : ℚ →+* R} {z : R} {I : Type} [Fintype I]
    {x : I → A.Fiber ι z} (h : A.IsSplitting x)
    (hv : ∀ j, v j ∈ A.reg) (hu : ∀ i, u i ∈ A.reg)
    (r : I → R) (hD : ∀ k t, ∑ s, (x k).val (fr s) * D s t = r k * (x k).val (fr t)) :
    probe fr v u (Polynomial.eval₂RingHom ι z) D H =
      ∑ k, ∑ j, (x k).val (v j) * ∑ i, (r k * H j i) * (x k).val (u i) := by
  refine readAt_split fr h v u hv hu _ (fun k => r k • H) _ _ fun k j t i => ?_
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, ← mul_assoc,
    ← Finset.sum_mul, hD, Matrix.smul_apply, smul_eq_mul]
  exact mul_right_comm ..

lemma probe_map {S : Type} [CommRing S] (f : R →+* S) :
    f (probe fr v u σ D H) = probe fr v u (f.comp σ) (D.map f) (H.map f) := by
  simp [probe, readAt]

end

variable {T F U Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype U] [DecidableEq U] [Fintype Sh] [DecidableEq Sh]
  {C : Core T F} {p m l : ℕ} [Fact p.Prime] {s t : Shape}

def tile {R : Type} [CommRing R] [Algebra ℚ R] (W : Warp T U) (M : Panel T F s t)
    (l n : ℕ) (b : T → ℚ) (lbl : ℚ)
    (rd : F ⊕ T → R) (wd : F → R) :=
  M.runPiece W.r l l
    (W.deck b (algebraMap ℚ R) rd wd (algebraMap ℚ R lbl)) n

omit [DecidableEq T] [DecidableEq F] [DecidableEq U] in
lemma map_tile {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (W : Warp T U) (M : Panel T F s t)
    (l n : ℕ) (b : T → ℚ) (lbl : ℚ)
    (rd : F ⊕ T → R) (wd : F → R) (f : R →+* S) :
    (tile W M l n b lbl rd wd).map f = tile W M l n b lbl (f ∘ rd) (f ∘ wd) := by
  rw [tile, tile, Panel.map_runPiece, W.map_deck _ _ _ (algebraMap ℚ S),
    ← RingHom.comp_apply, Subsingleton.elim (f.comp _) (algebraMap ℚ S)]

def lvl {n : ℕ} [NeZero n] (r : ZMod n) : ℚ := QZ.rep (QZ.ofZMod n r)

section
variable (W : Warp T U) (M : Panel T F s t)
  (n : ℕ) (tag : Tag C p m) (fr : tag.A.Frame Sh)
  (v : t.pack F U l → tag.A) (u : s.pack F U l → tag.A) (r : ZMod (p^m))

def response : ℚ⟦X⟧ :=
  probe fr v u Polynomial.coeToPowerSeries.ringHom (tag.mark.D fr r)
    (tile W M l n tag.b (lvl r) C.rd C.wd)

omit [DecidableEq U] in
lemma response_rel {R : Type} [CommRing R] [Algebra ℚ R]
    (G : AlgRel ℚ ℚ⟦X⟧ R) {σ : ℚ[X] →+* R} (hσ : ∀ a : ℚ[X], G.rel a (σ a))
    {D : Matrix Sh Sh R} (hD : ∀ i j, G.rel (tag.mark.D fr r i j) (D i j))
    {rd : F ⊕ T → R} (hr : ∀ i, G.rel (C.rd i) (rd i))
    {wd : F → R} (hw : ∀ i, G.rel (C.wd i) (wd i)) :
    G.rel (response W M n tag fr v u r)
      (probe fr v u σ D (tile W M l n tag.b (lvl r) rd wd)) := by
  refine G.sum fun i _ => G.mul (hσ _) (G.sum fun j _ => G.mul (G.mul (hD _ _) ?_) (hσ _))
  let a := fun i => (⟨(C.rd i,rd i), hr i⟩ : G.graph)
  let b := fun i => (⟨(C.wd i,wd i), hw i⟩ : G.graph)
  let f := (RingHom.fst ℚ⟦X⟧ R).comp G.graph.val.toRingHom
  let g := (RingHom.snd ℚ⟦X⟧ R).comp G.graph.val.toRingHom
  change G.rel (tile W M l n tag.b (lvl r) (f ∘ a) (f ∘ b) i.2 j.2)
    (tile W M l n tag.b (lvl r) (g ∘ a) (g ∘ b) i.2 j.2)
  rw [← map_tile, ← map_tile]
  exact (tile W M l n tag.b (lvl r) a b i.2 j.2).property

end

omit [DecidableEq U] in
lemma Plan.read_eq (P : Plan T F U) (k : ℕ)
    (tag : Tag C p m) (fr : tag.A.Frame Sh)
    (n : Fin (P.terms k)) {i : ℕ} (hi : i < P.len)
    (v : P.row k (P.flat k) (i+1) → tag.A) (u : P.row k (P.flat k) i → tag.A)
    (y x) :
    read fr v u (P.raws k tag fr n i) y x =
      ∑ r, response P.W (P.panel k i y x) n tag fr v u r := by
  simp only [RCost.read, Plan.raws, Plan.supply, Plan.pieces, ite_eq_left hi, Matrix.of_apply,
    Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum, response, probe, readAt]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [Mark.stat, Core.station, tile, Warp.picks, lvl, Plan.flat]

end OAI.NumberTheory.Transcendence.MumfordTate.B
