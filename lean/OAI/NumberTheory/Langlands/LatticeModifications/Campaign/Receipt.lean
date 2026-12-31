module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lateral
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Alarm
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Roll

/-!
# Receipts

Transfer physical bill payments across a patch passage.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Gale
open Wall Scene Filter Set _root_.Topology MulOpposite

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

universe u
variable {I : Type u} {U : UFrame I} {r : Station I l y} {a : Badges}
  {ω : Arrays S a.slots} {H : ℝ} {β : I → ℝ}

namespace Watcher

def along (w : Watcher r.v Q) {I' : Type u} (f : I' → I) :
    Watcher (r.reindex f).v Q :=
  ⟨w.view,w.scene ∘ f,fun i => w.sees (f i)⟩

def cashZone {D : Type} (w : Watcher r.v Q) (hv : w.view.Views a.slots)
    (M : Layout l y a.slots) (b : Bill C.Strings D (Poster l B)) (β : I → ℝ) (R : ℝ) :=
  (w.stand hv M b).jobs r a β (R • 1)

lemma roll_along {D : Type} (w : Watcher r.v Q) (hv : w.view.Views a.slots)
    (C : Scene Q l.field) (L : Landing l B D) (s : Sounding)
    {I' : Type u} (f : I' → I) :
    (w.roll r a hv C L s).pullbackAlong f = (w.along f).roll _ a hv C L s := by
  unfold Registry.pullbackAlong roll
  congr 1
  funext n j x z y
  change (r.Allows a n (f j) x ∧ _) = _
  exact congrArg (· ∧ _) (propext ⟨fun h => ⟨h.tier,h.inside⟩, fun h => ⟨h.tier,h.inside⟩⟩)

end Watcher


variable {D J : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] [SMul J C.Strings]
  {L : Landing l B D}

variable {s : Skyfall r U a ω β H}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots}
  {M : Layout l y a.slots} {R d : ℝ}
  {b : Bill C.Strings D (Poster l B)}

theorem walk_receipt (t : Lateral L J C)
    (i : I) (ready : M.Ready (r.v i)) (chime : Chime (s.rain i))
    (hon : L.Honest b.toPacket)
    (Rpos : 0 < R)
    (pay : ∀ x, ⟨i,x⟩ ∈ w.cashZone hv M b β R → d ≤ s.rain i x)
    (g : J) {z : D} (hz : z ∈ L.support) (sel : op g • z ∈ b.sel)
    (x : r.poses a i)
    (inside : x.Inside r.x (r.micro i) a) (label : L.label z = w.label hv i x)
    (near : (w.scene i).Near (.const (β i * R + M.gap))
      ((w.scene i).shift (t.turn g) (w.launch b.x i))
      (w.strings hv i x)) :
    d ≤ s.rain i x := by
  let y := x.remark (hv.undo (t.turn g))
  have lab : L.label (op g • z) = hv.label y := by
    funext j
    rw [t.label g _ hz j, label]
    exact (hv.label_undo _ _ _).symm
  have yn : (w.scene i).Near (.const (β i * R + M.gap))
      (w.launch b.x i) ((w.sees i).strings hv.mem y) := by
    rw [show y = _ from (rfl : y = x.remark _), (w.sees i).strings_undo]
    exact near.shift_back
  obtain ⟨q,zone,off,eq⟩ := Layout.Ready.bill_to_zone hv w.sees (w.launch b.x)
    ready hon (mul_pos (s.width_pos i) Rpos) y yn sel lab
  have val : s.rain i q = s.rain i x :=
    (chime.2 y q off (fun j => (eq j).1) (fun j => (eq j).2)).trans (chime.1 ..)
  rw [← val]
  apply pay
  refine ⟨?_,?_⟩
  · intro c hc
    rw [off]
    exact inside c hc
  · change q ∈ (w.stand hv M b).zone i (β i • R • 1)
    rw [show β i • R • (1 : S.Pegboard a.slots → ℝ) = fun _ => β i * R by ext; simp]
    exact zone

/-- On walking along a passage, the price thus applies at an entire box
around a converging center. -/
theorem receipt (t : Lateral L J C) (soft : C.Soft)
    (conv : ∀ D, ∀ᶠ i in U.f, C.TagsNear (w.scene i) D)
    (ready : ∀ᶠ i in U.f, M.Ready (r.v i))
    (hon : L.Honest b.toPacket) (Rpos : 0 < R)
    (pay : s.High (w.cashZone hv M b β R) d)
    {z : I → D} (hz : ∀ᶠ i in U.f, z i ∈ L.support)
    {k : J} {γ} (walk : Passage U.ultra z b k γ) :
    ∃ x : ∀ i, (w.scene i).Strings,
      (∀ D, ∀ᶠ i in U.f, CrossNear (.const D) (k • b.x) (x i)) ∧
      ∀ c < d, ∀ᶠ i in U.f, ∀ p : r.poses a i,
        p.Inside r.x (r.micro i) a → L.label (z i) = w.label hv i p →
        (w.scene i).Near (.const (β i * R + M.gap)) (x i) (w.strings hv i p) →
          β i * c ≤ s.rain i p := by
  refine ⟨fun i => (w.scene i).shift (t.turn (γ i)) (w.launch b.x i), fun D => ?_, fun c h => ?_⟩
  · filter_upwards [conv D, ((t.cont.tendsto k).comp walk.tends).eventually (soft D b.x _)]
      with i tag near
    rw [← t.shift]
    exact near.crossNear.trans ((tag.rep_cross b.x).shifted _)
  · filter_upwards [ready,s.chime,pay c h,hz,walk.sel] with i e f g m n
    exact fun p => walk_receipt t i e f hon Rpos g _ m n p

namespace Skyfall

def Paid (s : Skyfall r U a ω β H) (w : Watcher r.v Q) (hv : w.view.Views a.slots)
    (M : Layout l y a.slots) (h g : D → C.Strings → ℝ) (t μ j R : ℝ)
    (b : Bill C.Strings D (Poster l B)) :=
  ∀ z ∈ b.sel, max (g z b.x) 0 < h z b.x →
    s.High (w.cashZone hv M b β R) (h z b.x - μ + t*j*R)

end Skyfall

variable {A : Type*} [Lattice A] {v : Viewport U} {E : Surface (U.Sky (r.poses a)) A}
  {P : Plaques J D} {p : Port P C.Strings (Poster l B)}
  {h g : D → C.Strings → ℝ}

/-- To prove the toll law it's enough to exclude an air alarm, behind
a reindexing of the station. The physical wharf uses cash zones.
-/
theorem Audible.tuned (aud : Audible r U a ω v.width E)
    (sound : Sounding) (ch : Capped h) (cg : Capped g)
    (M : Layout l y a.slots) (L : Landing l B D) (w : Watcher r.v Q)
    (hv : w.view.Views a.slots) (t ε μ : ℝ)
    (solve : ∀ {ξ c d j N}, p.Cleared μ ξ c d j N → ∀ R, d ≤ R →
      ∀ {I' : Type u} {V : UFrame I'} (f : I' → I), Tendsto f V.f U.f →
      ∀ {H} (s : Skyfall (r.reindex f) V a ω (v.width ∘ f) H),
        s.Reads ((w.along f).roll _ a hv C L sound) g →
        (∀ i, s.Paid (w.along f) hv M h g t μ j R (N i)) →
        s.Alarm ((w.along f).roll _ a hv C L sound) (fun z x => h z x - ε) → False) :
    (w.wharf r a hv rfl C L sound M v E).Tuned p h g t ε μ := by
  intro ξ c d j N cleared R hR m reads pay
  change (w.roll r a hv C L sound).Strikes _ _ _
  change (w.roll r a hv C L sound).Strikes _ _ _ at reads
  obtain ⟨cap,ch⟩ := ch
  apply aud.strikes m reads cg (cap - μ + t*j*R)
  intro I' V f hf H s carry rd
  rw [Watcher.roll_along] at rd ⊢
  apply solve cleared R hR f hf s rd
  intro i z hz active
  have paid : E.Covers m (U.sees (w.cashZone hv M (N i) v.width R))
      (fun _ => h z (N i).x - μ + t*j*R) :=
    pay i z hz active
  exact carry _ _ (add_le_add_left (sub_le_sub_right (ch ..) _) _) paid
