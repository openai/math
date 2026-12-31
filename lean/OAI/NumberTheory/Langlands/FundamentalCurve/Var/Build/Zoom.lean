module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Relax


/-!
# Through the passive aperture
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}

omit [Serre.Available] in
lemma Mount.blowup {A : R.N} (m : Mount A) (e : x.Emb m.src)
    (passive : Lives (Set.range e)ᶜ m.pay.ker)
    (pos : 0 < mass x) (a : x.space.Cut) :
    rk (m.pay.push (cyl[e] a)) = len R.G (R.nGen A) / mass x * rk a := by
  have h : rk (m.pay.push (cyl[e] a)) =
      rk (cyl[e] a) - rk (cyl[e] a ⊓ m.pay.ker) :=
    eq_sub_of_add_eq ((len _).sb_push_add ..)
  rw [h, ← codim_epic m.ep, codim]
  obtain ⟨y,f,rfl⟩ := splitLast e
  have cov : (Set.range ((inr y x).trans f.emb))ᶜ ⊆ Set.range ((inl y x).trans f.emb) := by
    intro i hi
    obtain ⟨j|j,rfl⟩ := f.equiv.surjective i
    · exact ⟨j,rfl⟩
    · exact (hi ⟨j,rfl⟩).elim
  obtain ⟨b,bk⟩ := passive _ cov
  rw [← bk, insertA_trans, insertA_trans, ← insertA_inf]
  simp only [VTape.rk_insert_iso, insertA_inl, insertA_inr]
  rw [inf_comm, ← Sb.tensor_eq_inf, Sb.rk_tensor, Sb.rk_tLeft_sub, Sb.rk_tRight_sub]
  change mass y * rk a - _ = (mass m.src - rk b * mass x) / _ * _
  rw [← mass_iso f, mass_pair, ← sub_mul, ← sub_mul, mul_div_cancel_right₀ _ pos.ne']

namespace Print
open Filter Topology
variable {p : Print X} {e : ∀ i, x.Emb (p.src i)}
variable {S T : Sb X} {a b : x.space.Cut}

def Zoom (p : Print X) (e : ∀ i, x.Emb (p.src i)) :=
  ∀ i, Lives (Set.range (e i))ᶜ (p.tick i).pay.ker

def Seen (p : Print X) (e : ∀ i, x.Emb (p.src i)) (a : x.space.Cut) (S : Sb X) :=
  p.Shows S (fun i ↦ cyl[e i] a)

namespace Seen

lemma top : p.Seen e ⊤ ⊤ :=
  (Shows.top p).congr fun _ ↦ (insertA_top ..).symm

lemma rank (z : p.Zoom e) (pos : 0 < mass x) (h : p.Seen e a S) :
    rk S = len _ X / mass x * rk a :=
  tendsto_nhds_unique (Track.rank h) <|
    (((tendsto_len X).div_const _).mul_const _).congr fun i ↦
      ((p.tick i).blowup (e i) (z i) pos a).symm

lemma inf (z : p.Zoom e) (h : p.Seen e a S) (g : p.Seen e b T) :
    p.Seen e (a ⊓ b) (S ⊓ T) := by
  refine (Track.inf h g).congr_all fun i ↦ (p.tick i).ep.pull_injective ?_
  simp only [Mor.pull_inf, Mor.pull_push, insertA_inf]
  let w : Wiring (p.src i).space.Cut (p.src i).pos := wiring (fun x ↦ x) monotone_id (fun _ ↦ le_rfl)
  have on (a : x.space.Cut) : w.on_ (Set.range (e i)) (cyl[e i] a) :=
    lives_cyl (e i) (Set.mem_range_self) a
  exact (w.distribute (on a) (on b) (z i)).symm

lemma infs {J : Type} (z : p.Zoom e) {a : J → x.space.Cut} {S : J → Sb X}
    (h : ∀ j, p.Seen e (a j) (S j)) (K : Finset J) :
    p.Seen e (K.inf a) (K.inf S) := by
  classical
  induction K using Finset.induction with
  | empty => exact top
  | insert i _ _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    exact inf z (h i) ih

lemma dist (z : p.Zoom e) (pos : 0 < mass x) (h : p.Seen e a S) (g : p.Seen e b T) :
    dist S T = len _ X / mass x * dist a b := by
  change rdist _ _ = _ * rdist _ _
  simp only [rdist,gap,rank z pos h,rank z pos g,
    rank z pos (inf z h g), rank z pos (inf z g h)]
  ring

lemma stripe [Arith.NeutralTensor R] {q : Print Y} {f : ∀ i, y.Emb (q.src i)}
    {b : y.space.Cut} {T : Sb Y}
    (h : p.Seen e a S) (g : q.Seen f b T) :
    (p.pair q).Seen (fun i ↦ (e i).pair (f i)) (a.boxPlus b)
      (S.tensor ⊤ ⊔ (⊤ : Sb X).tensor T) := by
  refine (Track.sup (Shows.left h q) (Shows.right g p)).congr_all fun i ↦ ?_
  rw [← Mor.push_sup, Sb.boxPlus, ← insertA_inl, ← insertA_inr]
  apply congrArg
  refine Eq.trans ?_ (insertA_sup _ ((e i).pair (f i)) _ _).symm
  dsimp only
  rw [← insertA_trans, ← insertA_trans, ← insertA_trans, ← insertA_trans]; rfl

end Seen
end Print
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
