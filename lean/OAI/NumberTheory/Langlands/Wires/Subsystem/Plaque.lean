module

public import OAI.NumberTheory.Langlands.Wires.Restrict
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Allowed element predicates; panels
-/

@[expose] public noncomputable section

/-!
## Element formulas for allowed cuts
-/

namespace OAI.NumberTheory.Langlands.Wires.Subsystem

open scoped Ac
universe u v

variable {N M C : Ac.{u}} [Abel C] [Measured C] [Depths C]
variable {W : Wires M C} {F : AF N M} {s : W.Subsystem F}
variable {X Y Z : N} {d e : ℝ}

variable (s)

/-- Window (packaged to remember the subsystem). -/
def dab (_s : W.Subsystem F) (d : ℝ) : AF N C := F.seq (W.eval d)

def drip (h : d ≤ e) (X : N) : Mor (s.dab e X) (s.dab d X) := W.down h (F X)

theorem drip_epic (h : d ≤ e) (X : N) : (s.drip h X).Epic := W.down_epic h _

theorem drip_refl (d) (X : N) : s.drip (le_refl d) X = aid _ := W.down_refl _ _

theorem drip_seq {a} (h : d ≤ e) (k : a ≤ d) (X : N) :
    s.drip h X ≫ₐ s.drip k X = s.drip (k.trans h) X := W.down_seq h k _

theorem drip_nat (h : d ≤ e) (f : Mor X Y) :
    (s.dab e).map f ≫ₐ s.drip h Y = s.drip h X ≫ₐ (s.dab d).map f :=
  W.down_nat _ (F.map f)

/-- Allowed cut. -/
def Tint (R : Sb (s.dab d X)) : Prop := s.Mem (X := X) (d := d) R

/-- Allowed element predicate. -/
def Visible (P : El (s.dab d X) → Prop) : Prop :=
  ∃ R : Sb (s.dab d X), s.Tint R ∧ ∀ x, x ∈ R ↔ P x

variable {s} {P Q : El (s.dab d X) → Prop} {R : Sb (s.dab d X)}

namespace Tint

theorem bot : s.Tint (⊥ : Sb (s.dab d X)) := (s.allowed d).bot (X := X)

theorem pull (h : s.Tint R) (a : Mor Y X) :
    s.Tint (((s.dab d).map a).pull R) := (s.allowed d).pre a h

theorem push (h : s.Tint R) (a : Mor X Y) :
    s.Tint (((s.dab d).map a).push R) := (s.allowed d).map a h

theorem wider (hc : s.Compatible) (k : d ≤ e) :
    s.Tint ((s.drip k X).pull R) ↔ s.Tint R := hc k (X := X) R

theorem seen (h : s.Tint R) : s.Visible (· ∈ R) := ⟨R,h,fun _ => .rfl⟩

theorem test (h : s.Tint R) (a : Mor Y X) :
    s.Visible fun y => (s.dab d).map a y ∈ R :=
  ⟨_, h.pull a, fun _ => Mor.mem_pull⟩

end Tint
namespace Visible

theorem congr (h : s.Visible P) (he : ∀ x, P x ↔ Q x) : s.Visible Q :=
  (funext fun x => propext (he x)) ▸ h

theorem cut (h : s.Visible (· ∈ R)) : s.Tint R := by
  obtain ⟨S,hS,he⟩ := h
  rwa [← Sb.ext he]

theorem meet (h : s.Visible P) (k : s.Visible Q) : s.Visible fun x => P x ∧ Q x := by
  obtain ⟨R,hR,er⟩ := h
  obtain ⟨S,hS,es⟩ := k
  exact ⟨R ⊓ S,(s.allowed d).inf (X := X) hR hS,fun _ => by rw [Sb.mem_inf,er,es]⟩

theorem bind (Q : El (s.dab d X) → El (s.dab d Y) → Prop)
    (h : s.Visible fun v => Q ((s.dab d).map bip.fst v) ((s.dab d).map bip.snd v)) :
    s.Visible fun x => ∃ y, Q x y := by
  obtain ⟨R,hR,e⟩ := h
  refine ⟨_,hR.push bip.fst,fun x => ?_⟩
  rw [Mor.mem_push]
  constructor
  · rintro ⟨v,hv,rfl⟩; exact ⟨_,(e v).mp hv⟩
  · rintro ⟨y,hy⟩
    exact ⟨(s.dab d).pair x y,(e _).mpr (by simpa), by simp⟩

end Visible

theorem stain (s : W.Subsystem F) (d) (a : Mor X Y) (b : Mor Y Z) (x : El (s.dab d X)) :
    (s.dab d).map b ((s.dab d).map a x) = (s.dab d).map (a ≫ₐ b) x := by
  rw [AF.map_seq,Mor.seq_apply]

def Hue (s : W.Subsystem F) (g : Mor (s.dab d X) (s.dab d Y)) : Prop :=
  s.Tint ((s.dab d).graphSb g)

namespace Hue
variable {g : Mor (s.dab d X) (s.dab d Y)}

theorem test (h : s.Hue g) (a : Mor Z X) (b : Mor Z Y) :
    s.Visible fun z => g ((s.dab d).map a z) = (s.dab d).map b z :=
  (Tint.test h (bip.lift a b)).congr fun z => by
    rw [AF.mem_graphSb, stain, stain, bip.lift_fst,bip.lift_snd]

theorem pull (h : s.Hue g) {R} (hr : s.Tint R) : s.Tint (g.pull R) :=
  ((Visible.bind (fun x y => g x = y ∧ y ∈ R)
    ((h.test _ _).meet (hr.test _))).congr (Q := fun x => x ∈ g.pull R) (fun _ => by simp)).cut

end Hue

end OAI.NumberTheory.Langlands.Wires.Subsystem

/-!
## Restriction via panels: objects and arrows
-/

namespace OAI.NumberTheory.Langlands.Wires.Subsystem

open scoped Ac
universe u v

variable {N M C : Ac.{u}} [Abel C] [Measured C] [Depths C]
variable {W : Wires M C} {F : AF N M} {s : W.Subsystem F}
variable {X Y Z : N} {d e : ℝ}

class Equipped (s : W.Subsystem F) : Prop extends s.Enough

/-- An object of the restricted abelian category. The presentation is
part of the data. -/
structure Plaque (s : W.Subsystem F) where
  body : C
  wire : N
  span : ℝ
  base : Mor (s.dab span wire) body
  onto : base.Epic
  ground : s.Tint base.ker

namespace Plaque

variable (A B : s.Plaque)

/-- Presentation at any sufficiently large width. -/
def pour (h : A.span ≤ d) : Mor (s.dab d A.wire) A.body :=
  s.drip h _ ≫ₐ A.base

theorem narrow (h : A.span ≤ d) (k : d ≤ e) :
    s.drip k _ ≫ₐ A.pour h = A.pour (h.trans k) := by
  rw [pour,← Mor.seq_assoc,drip_seq]; rfl

theorem narrow_map (h : A.span ≤ d) (k : d ≤ e) (a : Mor X A.wire) (x : El (s.dab e X)) :
    A.pour h ((s.dab d).map a (s.drip k X x)) =
      A.pour (h.trans k) ((s.dab e).map a x) := by
  rw [← Mor.seq_apply,← Mor.seq_apply,← Mor.seq_assoc,← drip_nat,Mor.seq_assoc,
    narrow,Mor.seq_apply]

@[simp]
theorem poured : A.pour le_rfl = A.base := by rw [pour,drip_refl,Mor.aid_seq]

theorem pools (h : A.span ≤ d) : (A.pour h).Epic :=
  (s.drip_epic h _).seq A.onto

/-- A cut of the object which is allowed when pulled back. -/
def Has (R : Sb A.body) : Prop := s.Tint (A.base.pull R)

def fleck (ha : A.span ≤ d) (hb : B.span ≤ d) (g : Mor A.body B.body)
    (a : Mor X A.wire) (b : Mor X B.wire) : Sb (s.dab d X) :=
  (((s.dab d).map a ≫ₐ A.pour ha ≫ₐ g) - ((s.dab d).map b ≫ₐ B.pour hb)).ker

theorem speck (ha : A.span ≤ d) (hb : B.span ≤ d) (g : Mor A.body B.body)
    (a : Mor X A.wire) (b : Mor X B.wire) (x) :
    x ∈ A.fleck B ha hb g a b ↔
      g (A.pour ha ((s.dab d).map a x)) = B.pour hb ((s.dab d).map b x) := by
  simp [fleck, sub_eq_zero]

def Gild (g : Mor A.body B.body) : Prop :=
  ∀ ⦃d⦄ (ha : A.span ≤ d) (hb : B.span ≤ d) ⦃X⦄ (a : Mor X A.wire) (b : Mor X B.wire),
    s.Visible fun x => g (A.pour ha ((s.dab d).map a x)) = B.pour hb ((s.dab d).map b x)

variable [Equipped s]

theorem has {R} (h : A.span ≤ d) : A.Has R ↔ s.Tint ((A.pour h).pull R) := by
  rw [Has,pour,Mor.seq_pull,Tint.wider Equipped.toEnough.compat]

omit [Equipped s] in
theorem bottom : A.Has ⊥ := by
  rw [Has,Mor.pull_bot]; exact A.ground

theorem level (h : A.span ≤ d) : s.Tint (A.pour h).ker := by
  rw [← Mor.pull_bot,← A.has]; exact A.bottom

theorem same (h : A.span ≤ d) (a b : Mor X A.wire) :
    s.Visible fun x => A.pour h ((s.dab d).map a x) = A.pour h ((s.dab d).map b x) :=
  ((A.level h).test (a-b)).congr fun _ => by simp [sub_eq_zero]

theorem bigger (ha : A.span ≤ d) (hb : B.span ≤ d) (k : d ≤ e)
    (g : Mor A.body B.body) (a : Mor X A.wire) (b : Mor X B.wire) :
    s.Tint (A.fleck B ha hb g a b) ↔ s.Tint (A.fleck B (ha.trans k) (hb.trans k) g a b) := by
  rw [← Tint.wider Equipped.toEnough.compat k]
  apply iff_of_eq; congr 1
  exact Sb.ext fun _ => by rw [Mor.mem_pull,speck,narrow_map,narrow_map,speck]

variable {A B} {g : Mor A.body B.body}
namespace Gild

theorem mk (ha : A.span ≤ d) (hb : B.span ≤ d)
    (h : ∀ ⦃X⦄ (a : Mor X A.wire) (b : Mor X B.wire),
      s.Visible fun x => g (A.pour ha ((s.dab d).map a x)) = B.pour hb ((s.dab d).map b x)) :
    A.Gild B g := by
  intro e ha' hb' X a b
  refine ⟨_,?_, A.speck B ha' hb' g a b⟩
  rw [A.bigger B ha' hb' (le_max_right d e),← A.bigger B ha hb (le_max_left d e)]
  apply Visible.cut
  exact (h a b).congr fun _ => by rw [speck]

/-- Liftability by a wire implies goodness. -/
theorem lift (ha : A.span ≤ d) (hb : B.span ≤ d) (f : Mor A.wire B.wire)
    (h : A.pour ha ≫ₐ g = (s.dab d).map f ≫ₐ B.pour hb) :
    A.Gild B g :=
  mk ha hb fun _ a b => (B.same hb (a ≫ₐ f) b).congr fun _ => by
    rw [← Mor.seq_apply (A.pour _),h,Mor.seq_apply,stain]

protected theorem id (A : s.Plaque) : A.Gild A (aid _) :=
  lift le_rfl le_rfl (aid _) (by simp)

theorem zero (A B : s.Plaque) : A.Gild B 0 :=
  lift (le_max_left A.span B.span) (le_max_right _ _) 0 (by simp)

omit [Equipped s] in
theorem neg (h : A.Gild B g) : A.Gild B (-g) :=
  fun _ ha hb _ a b => (h ha hb a (-b)).congr fun _ => by simp [neg_eq_iff_eq_neg]

omit [Equipped s] in
theorem plug (h : A.Gild B g) (ha : A.span ≤ d) (hb : B.span ≤ d) (a : Mor X A.wire)
    (Q : El (s.dab d X) → El B.body → Prop)
    (hq : s.Visible fun v => Q ((s.dab d).map bip.fst v)
      (B.pour hb ((s.dab d).map bip.snd v))) :
    s.Visible fun x => Q x (g (A.pour ha ((s.dab d).map a x))) := by
  refine (Visible.bind
    (fun x y => g (A.pour ha ((s.dab d).map a x)) = B.pour hb y ∧ Q x (B.pour hb y))
    ?_).congr (fun x => ?_)
  · exact Visible.meet ((h ha hb (bip.fst ≫ₐ a) bip.snd).congr fun _ => by rw [stain]) hq
  · constructor
    · rintro ⟨y,e,k⟩; rw [e]; exact k
    · intro k
      obtain ⟨y,e⟩ := B.pools hb (g (A.pour ha ((s.dab d).map a x)))
      exact ⟨y,e.symm, e.symm ▸ k⟩

omit [Equipped s] in
theorem add {g' : Mor A.body B.body} (h : A.Gild B g) (h' : A.Gild B g') :
    A.Gild B (g + g') := by
  intro d ha hb X a b
  simpa using h'.plug ha hb a
    (fun x y => g (A.pour ha ((s.dab d).map a x)) + y = B.pour hb ((s.dab d).map b x))
    ((h ha hb (bip.fst ≫ₐ a) ((bip.fst ≫ₐ b)-bip.snd)).congr fun _ => by
      rw [stain,stain,← eq_sub_iff_add_eq]; simp)

theorem seq {J : s.Plaque} {k : Mor B.body J.body} (h : A.Gild B g) (h' : B.Gild J k) :
    A.Gild J (g ≫ₐ k) := by
  let d := max A.span (max B.span J.span)
  have ha : A.span ≤ d := le_max_left _ _
  have hb : B.span ≤ d := le_max_of_le_right (le_max_left _ _)
  have hj : J.span ≤ d := le_max_of_le_right (le_max_right _ _)
  refine mk ha hj fun X a b => ?_
  simpa using h.plug ha hb a (fun x y => k y = J.pour hj ((s.dab d).map b x))
    ((h' hb hj bip.snd (bip.fst ≫ₐ b)).congr fun _ => by rw [stain])

omit [Equipped s] in
theorem inverse {i : IsoA A.body B.body} (h : A.Gild B i.hom) : B.Gild A i.inv :=
  fun _ hb ha _ a b => (h ha hb b a).congr fun _ => by
    constructor <;> (intro e; rw [← e]; simp)

theorem ker (h : A.Gild B g) : A.Has g.ker := by
  have ha := le_max_left A.span B.span
  rw [A.has ha]
  apply Visible.cut
  exact (h ha (le_max_right _ _) (aid _) 0).congr fun _ => by simp

theorem range (h : A.Gild B g) : B.Has g.range := by
  have ha := le_max_left A.span B.span
  have hb := le_max_right A.span B.span
  rw [B.has hb]
  apply Visible.cut
  refine (Visible.bind (fun x y => g (A.pour ha y) = B.pour hb x)
    (h ha hb bip.snd bip.fst)).congr fun x => ?_
  rw [Mor.mem_pull,Mor.mem_range]
  constructor
  · rintro ⟨y,hy⟩; exact ⟨_,hy⟩
  · rintro ⟨a,e⟩
    obtain ⟨y,rfl⟩ := A.pools ha a
    exact ⟨y,e⟩

end Gild
end Plaque
end OAI.NumberTheory.Langlands.Wires.Subsystem
