module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Tunes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Gear
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Facing
public import OAI.NumberTheory.Langlands.Aim

/-!
# Parts for the rehearsal
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

open Forms
variable [SecondCountableTopology T.K]
variable [B.Valid] [T.Valid] [HaveHeightSpectrum]
variable [Points B.k] [Points.FramesAPI B.k] [L.CoreScores] [L.Running]


open Align
variable {D : Type} {v : D → Legs n L.height} {δ : ℝ} {I J : Set (Fin n)}
variable {a : Instrument n d X} {b : Instrument n e Y}
variable {r : D → d → ℚ} {s : D → e → ℚ}

/-- A landing of the instrument in the screen. -/
def Lands (a : Instrument n d X) (f : a.C →ₐ[B.k] Screen L n) : Prop :=
  ∃ g, X.Placed g ∧ ∀ p x, view p (f x) = g (a.act p x)

abbrev ScriptMark (L : T.Level) [L.CoreScores] (n : ℕ) := Marking (house L) (room L n)

abbrev enclosure (m : ScriptMark L n) : Annex L := ⟨m.E, m.embed⟩

abbrev RowMap (L : T.Level) [L.CoreScores] (n : ℕ) (d : Type) :=
  (d → GaussRat) →ₗ[ℚ] (house L).Raw (room L n)

variable (m : ScriptMark L n)

def accent (u : RowMap L n d) : Accent (enclosure m) n d :=
  m.point.comp (u.toAddMonoidHom.comp
    { toFun := rationalRow
      map_add' := by intros; funext; simp [rationalRow]
      map_zero' := by funext; simp [rationalRow] })

structure Prox (I : Set (Fin n)) (v : D → Legs n L.height) (δ : ℝ) (w : D → Legs n m.E) : Prop where
  support j i : i ∉ I → w j i = 0
  dist_le j i : i ∈ I → dist (w j i) (m.embed (v j i)) ≤ δ


/-- An instrument plays a part close to prescribed vectors
on its allocated legs, for every landing. -/
def Part (I : Set (Fin n)) (v : D → Legs n L.height) (δ : ℝ)
    (a : Instrument n d X) (r : D → d → ℚ) : Prop :=
  ∀ f, Lands a f → ∃ u : RowMap L n d,
    Represents (house L) (room L n) (a.frame.map f) u ∧
    Plays _ a I (accent m u) ∧ Prox m I v δ (accent m u ∘ r)

variable {m}

omit [Algebra K0 B.k] [Points.FramesAPI B.k] [L.Running] in
lemma Prox.add {w y} (h : Prox m I v δ w) (k : Prox m J v δ y) (dis : Disjoint I J) :
    Prox m (I ∪ J) v δ (fun j => w j + y j) := by
  constructor
  · rintro j i hne
    change w j i + y j i = 0
    rw [h.support _ _ (fun t => hne (.inl t)), k.support _ _ (fun t => hne (.inr t)), add_zero]
  · intro j i hi
    change dist (w j i + y j i) _ ≤ _
    rcases hi with hi|hi
    · rw [k.support _ _ (Set.disjoint_left.mp dis hi), add_zero]
      exact h.dist_le j i hi
    · rw [h.support _ _ (Set.disjoint_left.mp dis.symm hi), zero_add]
      exact k.dist_le j i hi


lemma Part.mix {c : Instrument n (d ⊕ e) (X.tensor Y)} {f g}
    (ha : Part m I v δ a r) (hb : Part m J v δ b s)
    (hx : X.Pos) (hy : Y.Pos) (dis : Disjoint I J) (gc : c.Good)
    (h : a.Mix b c f g) :
    Part m (I ∪ J) v δ c (fun j => Sum.elim (r j) (s j)) := by
  rintro t ⟨l,hl,he⟩
  obtain ⟨u,hu,pu,qu⟩ := ha (t.comp f)
    ⟨_,hl.wr hy,fun p x => by rw [AlgHom.comp_apply, he, h.act₁]; rfl⟩
  obtain ⟨w,hw,pw,qw⟩ := hb (t.comp g)
    ⟨_,hl.wl hx,fun p x => by rw [AlgHom.comp_apply, he, h.act₂]; rfl⟩
  have eqn (x) : accent m (rowJoin u w) x =
      accent m u (x ∘ Sum.inl) + accent m w (x ∘ Sum.inr) := map_add m.point _ _
  have sp : (c.frame.map t).Splits ((a.frame.map f).map t) ((b.frame.map g).map t) :=
     Framed.Splits.map (p := c.frame) (x := a.frame.map f)
      (y := b.frame.map g) h.frame t
  refine ⟨_,hu.join hw sp,pu.mix pw dis gc h eqn,?_⟩
  unfold Function.comp
  simp only [eqn]
  exact qu.add qw dis

omit [B.Valid] [T.Valid] [HaveHeightSpectrum] [Points B.k] [Points.FramesAPI B.k] in
lemma Lands.pad {c : Instrument n d (X.tensor Z)} {f t}
    (h : Lands c t) (hp : a.Pads c f) : Lands a (t.comp f) := by
  obtain ⟨_,hl,he⟩ := h
  exact ⟨_,hl.wr hp.pos,fun p x => by rw [AlgHom.comp_apply, he, hp.act]; rfl⟩

lemma Part.seat (h : Part m I v δ a r) (hz : Z.Pos) (gc : (a.seat Z).Good) :
    Part m I v δ (a.seat Z) r := by
  intro t hl
  have hp := a.pads_seat hz
  obtain ⟨_,hu,pu,qu⟩ := h _ (hl.pad hp)
  exact ⟨_,hu,pu.pads gc hp,qu⟩

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
