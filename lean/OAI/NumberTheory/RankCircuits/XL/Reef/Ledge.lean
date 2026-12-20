module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Transport
public import OAI.NumberTheory.RankCircuits.XL.Classic.Match
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
variable {p : Nat.Primes} {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {E E' : WeierstrassCurve ℚ} {V W : GRep p}

abbrev Vec (R : Type*) := Fin 2 → R
abbrev Lane (p : Nat.Primes) := Vec ℤ_[p]
abbrev Leaf (p : Nat.Primes) := Vec (ZMod p)

/-- A compatible p-power grid of torsion in an abelian group. -/
structure Mesh (p : Nat.Primes) (G : Type) [AddCommGroup G] where
  node : ℕ → Lane p →+ G
  compat (k v) : node k v = p.val • node (k+1) v
  kernel (k v) : node k v = 0 ↔ ∃ w, v = (p.val^k : ℕ) • w
  full (k P) : (p.val^k : ℕ) • P = 0 → ∃ v, node k v = P

namespace Mesh

variable (m : Mesh p G)

lemma kill (k v) : (p.val^k : ℕ) • m.node k v = 0 := by
  rw [← map_nsmul, m.kernel]
  exact ⟨_,rfl⟩

def transport (e : G ≃+ H) : Mesh p H where
  node k := e.toAddMonoidHom.comp (m.node k)
  compat k v := (congrArg e (m.compat k v)).trans (map_nsmul ..)
  kernel k v := by simp [m.kernel]
  full k P h := by
    obtain ⟨v,hv⟩ := m.full k (e.symm P) (by rw [← map_nsmul, h, map_zero])
    exact ⟨v,(congrArg e hv).trans (e.apply_symm_apply _)⟩

end Mesh

/-- A compatible p-power grid with Galois action given by V. -/
structure Realization (E : WeierstrassCurve ℚ) (V : GRep p)
    extends Mesh p (Pt (spread E QB)) where
  action (g : GQ) (k v) :
    Pt.act (g : QB →+* QB) (node k v) = node k (V.rho g *ᵥ v)

def Realizes (E : WeierstrassCurve ℚ) (V : GRep p) :=
  Nonempty (Realization E V)

/-- All realizations for E at odd primes have local data as per A. -/
def Matches (E : WeierstrassCurve ℚ) (A : Classic.Atlas) :=
  ∀ (p : Nat.Primes), 2 < p.val → ∀ (V : GRep p), Realizes E V → A.Everywhere V

/-! ## mod p -/

def flush : Lane p →+ Leaf p where
  toFun v i := PadicInt.toZMod (v i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma flush_surjective : Function.Surjective (flush (p := p)) :=
  fun x => ⟨fun i => (x i).val, funext fun i =>
    (map_natCast PadicInt.toZMod _).trans (ZMod.natCast_zmod_val (x i))⟩

lemma flush_eq_zero (v : Lane p) : flush v = 0 ↔ ∃ w, v = p.val • w := by
  have hv (i) : flush v i = 0 ↔ ∃ a, v i = p.val • a := by
    change v i ∈ RingHom.ker PadicInt.toZMod ↔ _
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    simp only [nsmul_eq_mul]
    rfl
  constructor
  · intro h
    choose w hw using fun i => (hv i).mp (congrFun h i)
    exact ⟨w,funext hw⟩
  · rintro ⟨w,rfl⟩
    exact funext fun i => (hv i).mpr ⟨w i,rfl⟩

namespace Mesh
variable (m : Mesh p G)

lemma one_eq_zero (v) : m.node 1 v = 0 ↔ flush v = 0 := by
  rw [m.kernel, pow_one, flush_eq_zero]

/-- Residual mod-p grid. -/
def residue : Leaf p →+ G :=
  flush.liftOfSurjective flush_surjective ⟨m.node 1, fun v => (m.one_eq_zero v).mpr⟩

lemma residue_flush (v) : m.residue (flush v) = m.node 1 v := by simp [residue]

lemma residue_injective : Function.Injective m.residue := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨v,rfl⟩ := flush_surjective x
  rw [m.residue_flush,m.one_eq_zero]
  exact id

lemma residue_kill (x) : p.val • m.residue x = 0 := by
  obtain ⟨v,rfl⟩ := flush_surjective x
  rw [m.residue_flush]
  simpa using m.kill 1 v

lemma residue_full (P) (h : p.val • P = 0) : ∃ x, m.residue x = P := by
  obtain ⟨v,rfl⟩ := m.full 1 P (by simpa)
  exact ⟨_, m.residue_flush v⟩

end Mesh

lemma Realization.residue_action (r : Realization E V) (g : GQ) (x) :
    Pt.act (g : QB →+* QB) (r.residue x) = r.residue (V.bar.rho g *ᵥ x) := by
  obtain ⟨v,rfl⟩ := flush_surjective x
  rw [r.residue_flush,r.action,← r.residue_flush]
  exact congrArg r.residue (funext fun i => PadicInt.toZMod.map_mulVec (V.rho g) v i)

/-! ## Transport of realizations -/

lemma Realizes.twist (h : Realizes E V)
    (e : Pt (spread E QB) ≃+ Pt (spread E' QB))
    (he : ∀ g : GQ,
      (W.rho g = V.rho g ∧ ∀ P, Pt.act (g : QB →+* QB) (e P) = e (Pt.act g P)) ∨
      (W.rho g = -V.rho g ∧ ∀ P, Pt.act (g : QB →+* QB) (e P) = -e (Pt.act g P))) :
    Realizes E' W := by
  obtain ⟨r⟩ := h
  refine ⟨⟨r.toMesh.transport e, fun g k v => ?_⟩⟩
  change Pt.act (g : QB →+* QB) (e (r.node k v)) = e (r.node k (W.rho g *ᵥ v))
  rcases he g with ⟨hg,hg'⟩ | ⟨hg,hg'⟩
  · rw [hg',r.action,hg]
  · rw [hg',r.action,hg,Matrix.neg_mulVec,map_neg,map_neg]

lemma Realizes.change [E.IsElliptic] (h : Realizes E V)
    (c : WeierstrassCurve.VariableChange ℚ) (hc : c • E = E') : Realizes E' V :=
  h.twist (Pt.spreadChange c hc) (fun _ => .inl ⟨rfl,fun _ => (Pt.spreadChange_act ..).symm⟩)

lemma Matches.change [E.IsElliptic] {A} (h : Matches E A)
    (c : WeierstrassCurve.VariableChange ℚ) (hc : c • E = E') : Matches E' A := by
  subst E'
  intro p hp V hv
  exact h p hp V (hv.change c⁻¹ (inv_smul_smul ..))

/-! ## Output -/

/-- Elliptic Galois representations and compatibility with local factors.
Discharged in Reef. -/
class Ledge : Prop where
  tate (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :
    ∃ V : GRep p, Realizes E V
  based {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    (b : Leaf p →+ Pt (spread E QB)) (hb : Function.Injective b) :
    ∃ (V : GRep p) (r : Realization E V), r.residue = b
  matchPoly (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ A, Matches E A ∧
      ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q

end OAI.NumberTheory.RankCircuits.XL.Reef
