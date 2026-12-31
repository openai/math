module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Sap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Mint

/-!
# Synthesis of the single-wire input

Abstraction at the seam between the Hasse theory (signatures by flags,
priced powers for a maximal signature) and the finite-level canopy
argument. We allow the caller to specify the representative for each
multiple of a class, rather than literally return sections of tensor
powers. The payment is in the local `Notch` normalization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open AG Space _root_.CategoryTheory Hasse
open scoped TensorProduct

variable {R : Roster} {X : Space R.k} {G : GD X}
  {n D b : ℕ} {s : GhostSystem R.p G n}

def honey (a : Hasse.Action s D) (L : s.Lat) :=
  ((R.p:ℚ)^D / (R.p^D - 1)) • (a.back L).relPic L

structure Nectar (a : Hasse.Action s D) (L : s.Lat) (b : ℕ) where
  sig : X.Pt → Sig b n
  stable (t) : sig (ptMap G.src t) = sig (ptMap G.tgt t)
  closed (σ) : IsClosed {x | sig x ≤ σ}
  reads {A : R.Alg} [PerfectRing A R.p] (x : X A) (σ) :
    (a.pair L x).HasSig σ ↔ ∀ p, sig (point x p) = σ
  transport {K : Type} [Field K] [Algebra R.k K] [ZeroCast K R.p] [PerfectRing K R.p]
    (x y : X (CommAlgCat.of R.k K)) (h : (a.pair L x).Arrow (a.pair L y) 1) :
    sig (point x ⊥) = sig (point y ⊥)
  pour (σ : Sig b n) (hmax : ∀ x, sig x ≤ σ)
    (d : ℕ) (hd : 0 < d) (M : ℕ → ELine G)
    (pow : ∀ i, (M i).cls = i • (M 1).cls)
    (eq : d • honey a L = (1:ℚ) ⊗ₜ[ℤ] (M 1).cls) :
    ∃ i : ℕ, 0 < i ∧ ∃ sec : (M i).val.sheaf.Sec,
      (M i).sheaf.InvariantSec sec ∧
      sec.nonvanishing = {x | sig x = σ} ∧
      ∀ (A : ValEnv R.k) [PerfectRing A.R R.p] (x : X A.R),
        sig (point x ⊥) = σ →
        ∃ t : (a.pair L x).Price σ (fun v => A.val (A.ι v)),
          t.budget.normal = (⟨M i,sec,((i:ℝ)*d)⁻¹⟩ : Notch G).price A x

class Pollen (R : Roster) : Prop where
  nectar {X : Space R.k} {G : GD X} [PerfectLocal R.p X] [PerfectLocal R.p G.arr]
    {n D b : ℕ} {s : GhostSystem R.p G n} {a : Hasse.Action s D} {L : s.Lat} :
    a.Margin L b → 2*b+1 < R.p^D → Nonempty (Nectar a L b)
  diff {X : Space R.k} {G : GD X} [PerfectLocal R.p X] [PerfectLocal R.p G.arr]
    {n D b : ℕ} {s : GhostSystem R.p G n} {a : Hasse.Action s D} {L M : s.Lat} :
    a.Margin L b → 2*b+1 < R.p^D → L.Near M →
    honey a M = honey a L + L.relPic M

lemma rate_eq {w : ℚ ⊗[ℤ] EPic G} {c : EPic G} {d : ℕ}
    (eq : d • w = (1:ℚ) ⊗ₜ[ℤ] c) (i : ℕ) :
    (i*d) • RealCoeff.ratIn w = RealCoeff.of (i • c) := by
  rw [mul_smul, ← map_nsmul RealCoeff.ratIn, eq,RealCoeff.ratIn_tmul,
    one_smul, map_nsmul]

namespace Nectar

variable {a : Hasse.Action s D} {L : s.Lat} (q : Nectar a L b)

lemma shade (σ : Sig b n) (hmax : ∀ x, q.sig x ≤ σ) :
    EPicR.Shade (RealCoeff.ratIn (honey a L)) {x | q.sig x = σ} := by
  obtain ⟨d,hd,c,e⟩ := RealCoeff.clear_rat (honey a L)
  obtain ⟨i,hi,t,h,nv,_⟩ := q.pour σ hmax d hd (fun i => (i • c).rep)
    (by simp) (by simpa)
  exact ⟨i*d,mul_pos hi hd,i • c,rate_eq e i,_,EPic.cls_rep _,t,h,nv⟩

lemma field {K : Type} [Field K] [Algebra R.k K] [ZeroCast K R.p] [PerfectRing K R.p]
    (x : X (CommAlgCat.of R.k K)) (σ) :
    (a.pair L x).HasSig σ ↔ q.sig (point x ⊥) = σ := by
  refine (q.reads x σ).trans ?_
  exact ⟨fun h => h _, fun h p => by rw [Subsingleton.elim p ⊥,h]⟩

end Nectar
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
