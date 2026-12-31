module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Reservation
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Bands
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Series

/-!
# A spectral dust screen for each reservation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

open Sky MeasureTheory
variable {o : Venue K} {f : Flight o} {A B : ℝ}

local notation "P₀" => P.outer I
local notation "v₀" => v.outer V
local notation "P₁" => deck (P.outer I)
local notation "v₁" => high (v.outer V)
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, Subsingleton (Eval (C i))]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable [(V.prod U).CI]
variable {X Y Z : Estate C V P v K F}

variable [TangentAPI.{u}]

namespace Balcony

variable (x : (o.window X).Ticket)

def watch : Spot o X x.B :=
  Spot.ticket x.d_pos x.density_pos x.B_pos x.a

abbrev relay := (Reservation.letter x).up
abbrev stamp := (relay x).issue.post

abbrev mark (p) := (watch x).see ((watch x).flag.cut p x.H)

lemma range : (stamp x).range = mark x x.B :=
  ((relay x).range).symm.trans (congrArg _ (Reservation.range x))

lemma image {p} (hp : p ≤ x.B) :
    (stamp x).send (mark x p) = e.see v₀ x.a.target (x.image p).val :=
  ((relay x).send ((Reservation.flag x).cut p x.H).val).symm.trans
    (congrArg _ (Reservation.image x hp))

lemma bounds {p} (hp : p ≤ x.B) : mark x p ≤ (stamp x).range := by
  rw [range]
  exact (relay x).mono (show ((Reservation.flag x).cut _ _).val ≤ _ from
    (Reservation.flag x).mono hp x.H)

variable (f : Flight o)

lemma fits : ((watch x).screen f).hi ≤ (stamp x).range := by
  rw [range]
  exact (watch x).upper f x.H_pos

def screen : e.Leaf v₀ x.a.target ι :=
  (stamp x).photo _ (fits x f)

lemma u : (screen x f).u = (o.window X).density := rfl
lemma cap : (screen x f).B = x.B := rfl

lemma shows : e.ShowsMarks v₀ x.a.target (screen x f)
    x.floor.val (x.image x.B).val (fun p => (x.image p).val) where
  lower := (stamp x).floor_le _
  upper := by
    rw [← image x le_rfl, ← range]
    exact (stamp x).mono (fits x f)
  tight := ((relay x).issue.slide (fun i => (v₁).width i * 1) (fits x f)).trans
    ((stamp x).mono ((watch x).tight f).le)
  rolls := ((relay x).issue.slide (fun i => (v₀).width i.2 * e.s i.1) (fits x f)).trans
    (((stamp x).mono ((watch x).rolls f).le).trans (stamp x).bot.le)
  shows b hb := by
    rw [← image x hb]
    let s := (watch x).screen f
    have hl := s.lo_le_hi.trans (fits x f)
    change ((stamp x).send s.lo ⊔ _) ⊓ (stamp x).send s.hi = _
    rw [← (stamp x).sup hl (bounds x hb),
      ← (stamp x).inf (sup_le hl (bounds x hb)) (fits x f)]
    exact congrArg (stamp x).send ((watch x).marks f hb x.H_pos)

abbrev Button := (x.a.target.outer W).Watt
variable (a : Button x)

abbrev total : X.Switch := series (tower x.a) a
abbrev showAt := ((watch x).stand f).screen (total x a)
abbrev key := (relay x).issue.play a


lemma total_mask (s) :
    (key x a).pack (((watch x).screen f).mask s) = (showAt x f a).mask s :=
  (play_series P₁ v₁ (tower x.a) a
    (((watch x).stand f).spectrum.mask (o.canvas ⁻¹' s))).symm

lemma total_fits : (showAt x f a).hi ≤ (key x a).issue.post.range :=
  (total_mask x f a univ).ge.trans
    (((key x a).mono (fits x f)).trans (key x a).range.le)

omit [Serre.Available] [TangentAPI] in
private lemma screen_ext {D : Ac} [Abel D] [EMeasured D] {E : D}
    (r s : Screen ι E) (hu : r.u = s.u) (hb : r.B = s.B) (hm : ∀ g, r.mask g = s.mask g) :
    r = s := by
  cases r
  cases s
  congr
  exact funext hm

lemma powered :
    a.screen (screen x f) =
      (key x a).issue.post.photo (showAt x f a) (total_fits x f a) := by
  refine screen_ext _ _ rfl rfl ?_
  intro g
  exact ((key x a).send (((watch x).screen f).mask g)).trans
    (congrArg (key x a).issue.post.send (total_mask x f a g))

end Balcony

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
