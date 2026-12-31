module

public import OAI.NumberTheory.Langlands.ED.StrictGauge
public import OAI.NumberTheory.Langlands.ED.Pivot
import OAI.NumberTheory.Langlands.AllowLoop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.Bind

/-!
# Strict frames with a universal projected-word property
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ED Division ArithmeticIntersections Arith
open scoped Ac

variable [Division] {k : Type} [Field k] [Algebra K0 k]
variable {R : Arith} {d : Type} [Fintype d] {A : Diagram d R.B}

abbrev ArrowOf (A : Diagram d R.B) W V :=
  Mor (R.gen (A W)) (R.gen (A V))

variable {s : k →+* R.k} {B : CommAlgCat.{0} k}

section

variable {C : Ac.{0}} (F : AF R.G C)
    (q : ∀ W, Mor (F (R.gen (A W))) (F (R.gen (A W))))

def Tells {W V} (f : ArrowOf A W V) :=
  q W ≫ₐ F.map f = F.map f ≫ₐ q V

structure Hark (s : k →+* R.k) (z : ∀ W, ArrowOf A W W) : Prop where
  word {W V} (a : Arrow W V) : Tells F q (R.gen.map (A.map a))
  z W : Tells F q (z W)
  scalar (t : k) : Tells F q (W := 0) (R.genericScalar s t _)

omit [Field k] [Algebra K0 k] in
lemma Tells.add {W V} {f g : ArrowOf A W V} (h : Tells F q f) (i : Tells F q g) :
    Tells F q (f + g) := by
  rw [Tells,AF.map_add,Mor.seq_add,Mor.add_seq,h,i]

lemma Tells.seq {W V U} {f : ArrowOf A W V} {g : ArrowOf A V U}
    (h : Tells F q f) (i : Tells F q g) :
    Tells F q (f ≫ₐ g) := by
  rw [Tells,AF.map_seq, ← Mor.seq_assoc,h,Mor.seq_assoc,i,Mor.seq_assoc]

omit [Algebra K0 k] in
private lemma hears_word (p : Pivoting (A.post R.gen)) (a : Hark F q s p.z)
    {W V} {f : Mor ((A.post R.gen) W) ((A.post R.gen) V)} (h : p.Word f) : Tells F q f := by
  induction h with
  | id => erw [Tells,AF.map_aid,Mor.seq_aid,Mor.aid_seq]
  | arrow => exact a.word _
  | z => exact a.z _
  | add _ _ h k => exact h.add _ _ k
  | seq _ _ h k => exact h.seq _ _ k
  | back W x =>
    have t : Tells F q (p.step W x).hom := by
      rw [p.pivot]
      exact (a.word _).add _ _ ((a.z W).seq _ _ (a.word _))
    apply (F.iso (p.step W x)).hom_isIso.cancel_left.mp
    erw [← Mor.seq_assoc,← t,Mor.seq_assoc,← AF.map_seq,IsoA.hom_inv,AF.map_aid,
      Mor.seq_aid,← Mor.seq_assoc,← AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq]

end

/-- Projectors natural through the diagram commute after mounting on this frame. -/
def Latch {X : R.Bundle} (z : ∀ W, ArrowOf A W W) (g : Gauge A X)
    (ρ : B →ₐ[k] R.End s X.gen) : Prop :=
  ∀ {C : Ac.{0}} (F : AF R.G C)
    (q : ∀ W, Mor (F (R.gen (A W))) (F (R.gen (A W)))), Hark F q s z →
    ∃ u, (∀ W, u ≫ₐ F.map (g.e W).inv = F.map (g.e W).inv ≫ₐ q W) ∧
      (∀ b, u ≫ₐ F.map (KEnd.hom (ρ b)) = F.map (KEnd.hom (ρ b)) ≫ₐ u)

/-- A strict calibrated player. -/
structure Palm (s : k →+* R.k) (z : ∀ W, ArrowOf A W W) (X : R.Bundle) where
  g : Gauge A X
  B : CommAlgCat.{0} k
  ρ : B →ₐ[k] R.End s X.gen
  x : Framed k d B
  reads : g.Reads x (fun b => KEnd.hom (ρ b))
  strict : g.Strict
  operator (b) : X.Strict X (KEnd.hom (ρ b))
  latch : Latch z g ρ

variable {z : ∀ W, ArrowOf A W W} {X Y : R.Bundle}

lemma Palm.shift (p : Palm s z X) {i} (hi : X.StrictIso Y i) : Nonempty (Palm s z Y) := by
  let c := KEnd.conj (R.genericScalar s) i
  let g : Gauge A Y := ⟨fun W => (p.g.e W).trans i⟩
  refine ⟨⟨g,p.B,c.toAlgHom.comp p.ρ,p.x,?_,fun W => (p.strict W).trans hi,
    fun b => hi.inv.seq ((p.operator b).seq hi.hom),?_⟩⟩
  · intro W V a
    change _ = i.inv ≫ₐ KEnd.hom (p.ρ _) ≫ₐ i.hom
    have e : p.g.op a = KEnd.hom (p.ρ _) := p.reads a
    rw [← e]
    simp [Gauge.op,g]
  intro C F q h
  obtain ⟨u,h,k⟩ := p.latch F q h
  have j {V} (f : Mor (F X.gen) V) : F.map i.hom ≫ₐ F.map i.inv ≫ₐ f = f := (F.iso i).hom_inv_seq _
  refine ⟨F.map i.inv ≫ₐ u ≫ₐ F.map i.hom,fun W => ?_, fun b => ?_⟩
  · simp [g,j,h]
  · change _ ≫ₐ F.map (i.inv ≫ₐ KEnd.hom (p.ρ b) ≫ₐ i.hom) =
      F.map (i.inv ≫ₐ KEnd.hom (p.ρ b) ≫ₐ i.hom) ≫ₐ _
    simp only [AF.map_seq,Mor.seq_assoc,j]
    rw [← Mor.seq_assoc u, k, Mor.seq_assoc]

lemma palm [Laws] (p : Pivoting (A.post R.gen))
    (hid : ∀ W, A.map (Division.id W) = aid (A W))
    (hadd : ∀ {W V} (a b : Arrow W V), A.map (a+b) = A.map a + A.map b)
    (hs : ∀ a : K0, R.genericScalar s (algebraMap K0 k a) _ =
      R.gen.map (A.map (a • Division.id 0)))
    (hz : ∀ W, Bundle.Strict (A W) (A W) (p.z W))
    (hp : ∀ W x, Bundle.Strict (A (W + twice x)) (A W) (p.step W x).inv) :
    Nonempty (Palm (A := A) s p.z (A 0)) := by
  have j {W V} {f : Mor ((A.post R.gen) W) ((A.post R.gen) V)}
      (w : p.Word f) : Bundle.Strict (A W) (A V) f := by
    induction w with
    | id => exact (Bundle.strictIso_refl _).hom
    | arrow => exact Bundle.strict_map ..
    | z => exact hz _
    | back => exact hp ..
    | add _ _ h k => exact h.add k
    | seq _ _ h k => exact h.seq k
  obtain ⟨B,ρ,x,_,m,e,_⟩ := p.loop_algebra (R.genericScalar s)
    (by intro; dsimp only [Diagram.post]; rw [hid,AF.map_aid])
    (by intros; dsimp only [Diagram.post]; rw [hadd,AF.map_add]) hs
  have mem (b : B) := m.le (show ρ b ∈ ρ.range from ⟨_,rfl⟩)
  let g : Gauge A (A 0) := ⟨p.path⟩
  refine ⟨⟨g,B,ρ,x,fun a => (e a).symm,
    fun W => ⟨j (p.path_word W).1,j (p.path_word W).2⟩,fun b => ?_,?_⟩⟩
  · specialize mem b
    generalize ρ b = t at *
    induction mem using Algebra.adjoin_induction with
    | mem _ h => exact j h
    | algebraMap => exact R.strictClass.integral ⟨_,Bundle.map_scalar ..⟩
    | add _ _ _ _ h k => rw [map_add]; exact h.add k
    | mul _ _ _ _ h k => exact k.seq h
  intro C F q a
  refine ⟨q 0, fun W => hears_word _ _ p a (p.path_word W).2, fun b => ?_⟩
  change Tells F q (W:=0) (V:=0) (KEnd.hom (ρ b))
  specialize mem b
  generalize ρ b = t at *
  induction mem using Algebra.adjoin_induction with
  | mem _ h => exact hears_word _ _ p a h
  | algebraMap => exact a.scalar _
  | add _ _ _ _ h k => rw [map_add]; exact h.add _ _ k
  | mul _ _ _ _ h k => exact k.seq _ _ h

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
