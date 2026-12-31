module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Permit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Book.Expand

/-!
# The moving pulse chord
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide Parlor
variable {ι : Type} [Fintype ι]
variable [MetricSpace Q] [RankMetric Q] {P : Parlor g V ι E Q} {K : Kite M ι L}
variable {Y : M.Sq ι} {b : Gate L Q} {B : Book g ι m}
variable {x v : M.Probe ι} {A R : ℝ}
variable {income : ℝ → M.Probe ι → ℝ}

variable {J : Shape}

/-- Book extended by fresh anchors to host one pulse that computes
cost along the whole velocity path. -/
structure Chord (B : Book g ι m) (Y : M.Sq ι) (x v : M.Probe ι)
    (B' : Book g ι (m.plus J)) (V : Voice D) (p : V.Air J) (r : ℝ) : Prop where
  into : B.Into B' (.plus m J)
  live : V.live p = true
  link (h : ℝ) : (B'.turn Y h).toBlocks₁₂ * V.col p = B.link (x + h • v)
  fee (h : ℝ) : M.rent (M.var (B'.turn Y h).toBlocks₂₂ (V.col p)) = r + h*rent Y v

namespace Chord

private lemma keys (a : V.Audible) [Nonempty ι] :
    ∃ J, ∃ p : V.Air J, V.live p = true ∧ (∀ j, V.col p j () = 1) ∧
      ∃ f : J.pos → ι, Function.Surjective f := by
  classical
  obtain ⟨u,l,h⟩ := a.key
  have hu : ∀ j, V.col u j () = 1 := by
    intro j
    cases j
    rw [h,M.eye_eq]; exact one_apply_eq ..
  suffices k : ∀ s : Finset ι, ∃ J, ∃ p : V.Air J, V.live p = true ∧
      (∀ j, V.col p j () = 1) ∧
      ∃ f : J.pos → ι, ∀ i ∈ s, ∃ j, f j = i by
    obtain ⟨J,p,w,c,f,z⟩ := k Finset.univ
    exact ⟨_,p,w,c,f,fun i => z i (Finset.mem_univ _)⟩

  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,u,l,hu,fun _ => Classical.arbitrary _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨_,p,_,c,f,w⟩ := ih
    obtain ⟨q,t⟩ := a.joint p u l
    refine ⟨_,q,t.live,?_,Sum.elim f (fun _ => i),fun k hk => ?_⟩
    · rintro (j|j) <;> rw [t.col]
      · exact c j
      · exact hu j
    · rcases Finset.mem_insert.mp hk with rfl|hk
      · exact ⟨.inr (),rfl⟩
      · obtain ⟨j,e⟩ := w k hk; exact ⟨.inl j,e⟩

omit [Fintype ι] in
private lemma keys_mul (f : J.pos → ι) (hf : Function.Surjective f)
    (q : M.Rect J.pos Unit) (hq : ∀ j, q j () = 1) (x : M.Rect ι Unit) :
    ∃ X : M.Rect ι J.pos, M.Split id f X ∧ X * q = x := by
  classical
  choose s hs using hf
  let X := Matrix.of fun i j => if j = s i then x i () else 0
  refine ⟨X,fun i j n => ite_eq_right (fun e => n (by rw [e,hs];rfl)), Matrix.ext (fun i t => ?_)⟩
  cases t
  simp [mul_apply,X,hq]

private lemma fee_compute {q : M.Rect J.pos Unit} {G : M.Rect J.pos ι}
    (py : M.PD Y) (eq : Gᴴ * q = M.inv Y * M.col v)
    (C : M.Sq J.pos) (h : ℝ) :
    M.rent (M.var (C + h • M.sandwich G Y) q) =
      M.rent (M.var C q) + h * rent Y v := by
  classical
  have adj : qᴴ * G = (M.col v)ᴴ * M.inv Y := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,py.inv.hermitian.eq] using
      congrArg Matrix.conjTranspose eq
  unfold ModeAlg.rent ModeAlg.var rent
  rw [map_add,map_smul,map_add,map_smul,smul_eq_mul,mul_add,mul_left_comm M.a h]
  congr 3
  rw [M.sandwich_apply,M.sandwich_apply,conjTranspose_conjTranspose,
    M.eval_apply,M.square_col, ← Matrix.mul_assoc (M.inv Y),M.tr_mul_comm (_ * M.col v)]
  simp only [Matrix.mul_assoc,eq]
  rw [← Matrix.mul_assoc Y,py.mul_inv,Matrix.one_mul, ← Matrix.mul_assoc,adj,Matrix.mul_assoc]

lemma make [Nonempty ι] (a : V.Audible) (B : Book g ι m) (py : M.PD Y)
    (x v : M.Probe ι) :
    ∃ J, ∃ B' : Book g ι (m.plus J), ∃ p r, Chord B Y x v B' V p r := by
  classical
  obtain ⟨J,p,l,c,f,hf⟩ := keys (ι := ι) a
  obtain ⟨X,sx,ex⟩ := keys_mul f hf _ c (M.col x)
  obtain ⟨U,su,eu⟩ := keys_mul f hf _ c (M.inv Y * M.col v)
  obtain ⟨t,leg⟩ := (B.legal.eventually_plus (A := J) (B.aim * X)).exists
  obtain ⟨B',e,_,_,b',aim⟩ := B.extend f leg
    (B.split_X.attach (B.split_aim.mul sx) ((M.split_eye f).smul _)) su.adj rfl

  have turn (h) : B'.turn Y h =
      M.attach (B.X + h • M.sandwich B.aim Y)
        (B.aim * X + h • (B.aim * Y * U)) (t • M.eye _ + h • M.sandwich Uᴴ Y) := by
    rw [Book.turn,B'.swing_smul,b',aim,M.sandwich_rows py.hermitian,
      conjTranspose_conjTranspose, ← M.attach_smul, ← M.attach_add]
  refine ⟨_,B',p,M.rent (M.var (t • M.eye _) (V.col p)),e,l,fun h => ?_,fun h => ?_⟩
  · rw [turn, Book.link]
    change (B.aim * X + h • (B.aim * Y * U)) * V.col p =
      B.aim * (M.col x + h • M.col v)
    rw [Matrix.add_mul,Matrix.smul_mul, Matrix.mul_assoc,ex,Matrix.mul_assoc,eu,
      Matrix.mul_assoc, ← Matrix.mul_assoc Y,py.mul_inv,Matrix.one_mul,Matrix.mul_add,Matrix.mul_smul]
  · rw [turn]
    exact fee_compute py (G := Uᴴ) (by rw [conjTranspose_conjTranspose,eu]) _ _

end Chord
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
