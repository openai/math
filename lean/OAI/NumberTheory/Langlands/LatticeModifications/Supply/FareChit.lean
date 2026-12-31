module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence

/-!
# Paying for a plain word
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Finset

lemma thin_pos (n) : 0 < thin n := by unfold thin; positivity

namespace Token

def name₀ (t : Token) : ℕ :=
  match t.kind with
  | .step k | .mark k _ => k
  | _ => 0

def fee₀ (t : Token) : ℚ :=
  match t.kind with
  | .step _ => mesh t.addr.n
  | _ => thin t.addr.n

/-- Payment badge (for a non-dust token). -/
def pay (t : Token) : Badge :=
  (Request.core t 1 0 (t.slot,t.name₀) t.fee₀).badge

def Dry (t : Token) : Prop := ∀ F, t.kind ≠ .dust F

lemma pay_injective : Function.Injective pay := by
  intro _ _ e
  cases Request.badge_injective e
  rfl

lemma pay_q (t : Token) : t.pay.q = t.fee₀ := by
  apply ite_eq_left
  unfold fee₀; split; exact mesh_pos _; exact thin_pos _

lemma pay_col (t : Token) : t.pay.col = (t.slot,t.name₀) := rfl
lemma pay_slot (t : Token) : t.pay.slot = t.slot := rfl
lemma pay_lane (t : Token) : t.pay.lane = t.addr.lane := rfl

namespace Dry

variable {t : Token}

@[elab_as_elim]
lemma cases' {P : Token → Prop} (h : t.Dry)
    (step : ∀ a s k i, P ⟨a,s,.step k,i⟩)
    (mark : ∀ a s k b i, P ⟨a,s,.mark k b,i⟩) : P t := by
  obtain ⟨_,_,k,_⟩ := t
  cases k; apply step; exact (h _ rfl).elim; apply mark

lemma base (h : t.Dry) (d) : t.base d = {t.pay} := by refine cases' h ?_ ?_ <;> intros <;> rfl

lemma grains (h : t.Dry) (d) : t.grains d = ∅ := by refine cases' h ?_ ?_ <;> intros <;> rfl

lemma width_cases (h : t.Dry) :
    (t.width = t.pay.width) ∨
    (t.width = 0 ∧ t.pay.q = thin t.addr.n ∧ ∃ b, t.kind = .mark t.name₀ b) := by
  refine cases' h ?_ ?_
  · intros; left; funext c
    rcases c; simp [Token.width,Badge.width,pay_col,pay_q,fee₀,name₀,eq_comm,ite_and]
  · intros; right; exact ⟨by ext; simp [Token.width],pay_q _,_,rfl⟩

lemma nonneg (h : t.Dry) (c) : 0 ≤ t.width c := by
  rcases h.width_cases with e|⟨e,_⟩
  · rw [e,Badge.width]; split; exact t.pay.pos.le; exact le_rfl
  · rw [e]; exact le_rfl

lemma lower (h : t.Dry) (c) : t.width c ≤ t.pay.width c := by
  rcases h.width_cases with e|⟨e,_⟩
  · rw [e]
  · rw [e,Badge.width]; split; exact t.pay.pos.le; exact le_rfl

lemma upper (h : t.Dry) (c) : t.pay.width c ≤ t.width c + thin t.addr.n := by
  rcases h.width_cases with e|⟨e,d,_⟩
  · rw [e]; exact le_add_of_nonneg_right (thin_pos _).le
  · rw [e,Pi.zero_apply,zero_add,Badge.width,d]; split; exact le_rfl; exact (thin_pos _).le

end Dry

end Token
namespace Tokens

/-- Payment for a plain word in badges. -/
def pay (A : Tokens) : Badges := A.image Token.pay

def slack (A : Tokens) : ℚ := ∑ t ∈ A, thin t.addr.n

variable {A B : Tokens}
lemma pay_empty : pay ∅ = ∅ := by simp [pay]
lemma pay_union : pay (A ∪ B) = A.pay ∪ B.pay := image_union ..
lemma pay_mono (h : A ⊆ B) : A.pay ⊆ B.pay := image_subset_image h
lemma pay_disjoint (h : Disjoint A B) : Disjoint A.pay B.pay :=
  disjoint_left.mpr fun _ a b => by
    obtain ⟨_,ha,rfl⟩ := mem_image.mp a
    obtain ⟨_,hb,e⟩ := mem_image.mp b
    cases Token.pay_injective e
    exact disjoint_left.mp h ha hb

lemma pay_width (A) (c) : (pay A).width c = ∑ t ∈ A, t.pay.width c :=
  sum_image Token.pay_injective.injOn

lemma pay_slots (A) : (pay A).slots = A.image Token.slot :=
  image_image

lemma slack_nonneg (A : Tokens) : 0 ≤ A.slack := sum_nonneg fun _ _ => (thin_pos _).le
lemma slack_mono (h : A ⊆ B) : A.slack ≤ B.slack :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (thin_pos _).le)

namespace Plain
lemma dry (a : A.Plain) {t} (h : t ∈ A) : t.Dry := a t h

lemma base (a : A.Plain) (T : Tray) : T.base A = A.pay := by
  ext x
  simp only [Tray.base,pay,mem_biUnion,mem_image]
  exact exists_congr fun _ => and_congr_right fun h => by rw [(a.dry h).base,mem_singleton,eq_comm]

lemma dust (a : A.Plain) (T : Tray) : T.dust A = ∅ := by
  ext x
  simp only [Tray.dust,mem_biUnion,notMem_empty,iff_false,not_exists,not_and]
  exact fun _ h => by rw [(a.dry h).grains]; simp

lemma lower (a : A.Plain) : A.width ≤ A.pay.width := by
  intro c; rw [pay_width]
  exact sum_le_sum fun _ h => (a.dry h).lower _

lemma upper (a : A.Plain) (c) : A.pay.width c ≤ A.width c + A.slack := by
  rw [pay_width,width,slack,←sum_add_distrib]
  exact sum_le_sum fun _ h => (a.dry h).upper c

lemma face {F} (a : A.Plain) (fit : A.Fits F) (s : F.supports A.width) : A.pay.face ⊆ F := by
  intro _ g
  obtain ⟨_,f,rfl⟩ := mem_image.mp g
  obtain ⟨t,h,rfl⟩ := mem_image.mp f
  rcases (a.dry h).width_cases with e|⟨_,_,_,e⟩
  · by_contra n
    have w : t.width t.pay.col ≤ A.width t.pay.col :=
      single_le_sum (f := fun t' => t'.width t.pay.col)
        (fun _ h => (a.dry h).nonneg _) h
    rw [e,Badge.width,ite_eq_left rfl,s _ n] at w
    exact t.pay.pos.not_ge w
  · exact fit.2 _ h _ _ e

lemma badges {T : Tray} (a : A.Plain) (n : T.Names) (h : A ⊆ T.kit.tokens) :
    A.pay ⊆ T.badges := by rw [←a.base T]; exact n.base_sub h

end Plain

lemma Steps.pay_width (a : A.Steps) : A.pay.width = A.width := by
  ext c; rw [Tokens.pay_width]; apply sum_congr rfl
  intro t h; rcases (a.plain.dry h).width_cases with e|⟨_,_,_,e⟩
  · rw [e]
  · exact (a.unmarked _ h _ _ e).elim

end Tokens

namespace Marker

def badge (m : Marker) (s : ℕ) := (m.token s).pay

lemma badge_markBadge (m : Marker) (s) : m.badge s = (m.token s).markBadge := rfl
lemma badge_slot (m : Marker) (s) : (m.badge s).slot = s := rfl
lemma badge_col (m : Marker) (s) : (m.badge s).col = (s,m.name s) := rfl
lemma badge_q (m : Marker) (s) : (m.badge s).q = thin m.addr.n := (m.token s).pay_q

lemma pay (m : Marker) : m.word.pay = m.slots.image m.badge := image_image
lemma badge_inj (m : Marker) : Function.Injective m.badge := fun _ _ h => congrArg Badge.slot h

lemma badge_mem {m : Marker} {s} (h : s ∈ m.slots) : m.badge s ∈ m.word.pay := by
  rw [pay]; exact mem_image_of_mem _ h

lemma pay_slots (m : Marker) : m.word.pay.slots = m.slots := by
  simp [pay,Badges.slots,image_image,Function.comp_def,badge_slot]

lemma pay_width (m : Marker) (s k) : m.word.pay.width (s,k) =
    if s ∈ m.slots ∧ m.name s = k then thin m.addr.n else 0 := by
  simp [pay,Badges.width,sum_image m.badge_inj.injOn,Badge.width,badge_col,badge_q,ite_and]

end Marker

lemma TestWord.pay_slots {F K R A m} (h : TestWord F K R A m) : A.pay.slots = m.slots := by
  apply Subset.antisymm
  · rw [Tokens.pay_slots,h.slots]
    exact image_subset_iff.mpr h.fits.1
  · rw [←m.pay_slots]; exact image_subset_image (Tokens.pay_mono h.marked.subset)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
