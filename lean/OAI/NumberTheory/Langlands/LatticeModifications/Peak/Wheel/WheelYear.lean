module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.RampYear
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Daybreak

/-!
# Wheel to Year: passing a fixed station through an outer frame

The upper station of `RampYear` can also be used with pad `1` (`wide`).
Here we verify basic conditions on Year wharves and provide
descent of ordinary-test, kite and swarm eligibility to layers.
For width descent we use **strict** padding slack.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel

open PIT Supply Filter
open scoped Topology Ac

variable {I : Type} {R : Turret} {s : Station I} {M : Machine I}

abbrev withPad (R : Turret) (s : Station I) (q : ℚ) : Station (R.Year I) :=
  { R.station s with pad := q }

abbrev plain (R : Turret) (L : Lamps M) : Lamps (R.machine M) :=
  fun y => L y.2

theorem stock {V : UFrame I} {K F} (h : WellStocked V K F) :
    WellStocked (R.frame V) (K ∘ Prod.snd) F where
  inflating k := (R.snd V).eventually (h.inflating k)
  lowMarks := (R.snd V).eventually h.lowMarks
  has_heading := by
    obtain ⟨l, h₁, h₂⟩ := h.has_heading
    exact ⟨l ∘ Prod.snd, h₁.comp (R.snd V), (R.snd V).eventually h₂⟩
  has_opening := by
    obtain ⟨l, h₁, h₂⟩ := h.has_opening
    exact ⟨l ∘ Prod.snd, h₁.comp (R.snd V), (R.snd V).eventually h₂⟩

theorem morning {V : UFrame I} {K F l} (h : Daybreak V K F l) :
    Daybreak (R.frame V) (K ∘ Prod.snd) F (l ∘ Prod.snd) where
  growing := h.growing.comp (R.snd V)
  has := (R.snd V).eventually h.has
  breaks := (R.snd V).eventually h.breaks

theorem roles {V : UFrame I} {p} (h : ManyRoles V p) :
    ManyRoles (R.frame V) (p ∘ Prod.snd) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,(R.snd V).eventually h⟩

theorem basic {v : Wharf M} (h : v.Basic) : (R.wharf v).Basic where
  stock := stock h.stock
  guard := by
    filter_upwards [(R.snd _).eventually h.guard]
    rintro y ⟨-,g⟩
    constructor
    · constructor <;> intros <;> trivial
    · intro J i X Y e r hr
      obtain ⟨a,b,u,v,k⟩ := g J X Y e r hr
      exact ⟨a,b,fun j => ⟨trivial,(u j).2⟩,fun j => ⟨trivial,(v j).2⟩,k⟩
  bank := (R.snd _).eventually h.bank
  exterior_bank := (R.snd _).eventually h.exterior_bank
  roles := roles h.roles
  exterior_roles := roles h.exterior_roles

variable {q : ℚ}

theorem aboard_aux {L : Lamps M} (h : Aboard s L) (hq : 0 ≤ q)
    (hr : (withPad R s q).Refills) : Aboard (withPad R s q) (plain R L) where
  stock := stock h.stock
  pad := hq
  trim _ := Turret.buffered_out
  refills := hr
  furnished _ := h.furnished _
  full _ := h.full _
  bound := by
    obtain ⟨c,h⟩ := h.bound
    exact ⟨c,(R.snd _).eventually h⟩
  positive := by
    obtain ⟨v,h⟩ := h.positive
    refine ⟨v,h.continuous, fun a b c hb hc => ?_⟩
    obtain ⟨η,pos,k,e⟩ := h.checks a b c hb hc
    exact ⟨η,pos,k,(R.snd _).eventually e⟩

theorem burst {V : UFrame I} {P : R.Year I → Prop} (h : ∀ᶠ y in (R.frame V).f, P y) :
    ∀ᶠ t in R.U.f, ∀ᶠ i in V.f, P (t,i) := (UFrame.eventually_prod _).mp h

theorem near (g : 0 ≤ s.pad) (l : q < s.pad) {y x} (h : Near (withPad R s q) y x) :
    ∀ᶠ t in R.U.f, Near s (y ∘ Prod.mk t) x := by
  have hx : s.F.supports x := h.supports
  have b : ∀ᶠ j in (R.frame s.U).f, ∀ c ∈ s.F, y j c ≤ x c + s.pad := by
    refine (eventually_all_finset s.F).mpr fun c _ =>
      (h.upper c (s.pad - q) (sub_pos.mpr l)).mono fun j hj => ?_
    change y j c ≤ x c + q + _ at hj
    linarith
  filter_upwards [burst h.current,burst h.le,burst b] with t ht hle hb
  refine ⟨hx,ht,hle,fun c e he => (ht.and hb).mono fun i hi => ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_right he.le)
  change y (t,i) c ≤ _
  by_cases hc : c ∈ s.F
  · exact hi.2 c hc
  · rwa [hx c hc, hi.1 c hc, zero_add]

theorem mark (g : s.Adjusted) (l : q < s.pad) {x A m} (h : Mark (withPad R s q) x A m) :
    ∀ᶠ t in R.U.f, Mark s x (A ∘ Prod.mk t) (m ∘ Prod.mk t) ∧ RoleSpare s.U (A ∘ Prod.mk t) := by
  filter_upwards [near g.pad l h.width,Turret.allowed_out (s:=s) h.allowed,
    burst h.marked,burst h.gate,
    show ∀ᶠ t in R.U.f, RoleSpare s.U (A ∘ Prod.mk t) from h.trim] with t e a b c d
  exact ⟨⟨h.white,e,a,b,c,g.trim _ d⟩,d⟩

theorem ord (g : s.Adjusted) (l : q < s.pad) {x A m} (h : OrdMark (withPad R s q) x A m) :
    ∀ᶠ t in R.U.f, OrdMark s x (A ∘ Prod.mk t) (m ∘ Prod.mk t) :=
  ((mark g l h.toMark).and (burst h.plain)).mono fun _ a => ⟨a.1.1,a.2⟩

theorem fits {A m Y} (h : Fits (withPad R s q) A m Y) :
    ∀ᶠ t in R.U.f, Fits s (A ∘ Prod.mk t) (m ∘ Prod.mk t) (Y ∘ Prod.mk t) :=
  ((burst h.disj).and (burst h.before)).mono fun _ e => ⟨e.1,e.2⟩

abbrev coin {Y} (c : Coins (R.machine M) Y) (t : R.T) : Coins M (Y ∘ Prod.mk t) :=
  fun i => c (t,i)

theorem credit {Y} {c : Coins (R.machine M) Y} (h : Credit (withPad R s q) c) :
    ∀ᶠ t in R.U.f, Credit s (coin c t) := by
  filter_upwards [Turret.allowed_out (s:=s) h.allowed,Turret.buffered_out h.spare,
    burst h.zero,burst h.mint] with _ a b c d
  exact ⟨a,b,c,d⟩

abbrev slip {y} (d : Slip (R.machine M) y) : Slip M y.2 := ⟨d.root,d.rest,d.fee⟩

theorem valid {y} {d : Slip (R.machine M) y} {A} (h : d.Valid A) : (slip d).Valid A :=
  ⟨h.principal,h.rest,h.mint⟩

theorem auth {A} {d : ∀ y, Slip (R.machine M) y} (h : Auth (withPad R s q) A d) :
    ∀ᶠ t in R.U.f, Auth s (A ∘ Prod.mk t) (fun i => slip (d (t,i))) :=
  (burst h).mono fun _ e => e.mono fun _ hd => valid hd

abbrev lot (p : Batch (R.machine M).N) (t : R.T) : Batch M.N := fun i => p (t,i)

abbrev slips {p} (d : Receipts (R.machine M) p) (t : R.T) : Receipts M (lot p t) :=
  fun i j => slip (d (t,i) j)

theorem slips_valid {V : UFrame I} {p} {d : Receipts (R.machine M) p} (h : Receipts.Valid (R.frame V) d) :
    ∀ᶠ t in R.U.f, Receipts.Valid V (slips d t) :=
  (burst h).mono fun _ e => e.mono fun _ hd j => valid (hd j)

variable {a b : Stamp (R.machine M)} {p : Batch (R.machine M).N}

theorem shoal (g : 0 ≤ s.pad) (l : q < s.pad) {x} (h : Shoal (withPad R s q) x p) :
    ∀ᶠ t in R.U.f, Shoal s x (lot p t) := by
  obtain ⟨y,h₁,h₂⟩ := h.width
  filter_upwards [near g l h₁,burst h₂,Turret.allowed_out (s:=s) h.allowed,
    Turret.buffered_out h.spare] with t e a b c
  exact ⟨⟨_,e,a⟩,b,c⟩

theorem swarm (g : 0 ≤ s.pad) (l : q < s.pad) {x} (h : Swarm (withPad R s q) x p) :
    ∀ᶠ t in R.U.f, Swarm s x (lot p t) := by
  obtain ⟨c,h₁⟩ := h.markers
  filter_upwards [shoal g l h.toShoal,burst h₁] with t e a
  exact ⟨e,h.white,c,a⟩

theorem draftable (g : 0 ≤ s.pad) (l : q < s.pad) {x} (h : Draftable (withPad R s q) x p) :
    ∀ᶠ t in R.U.f, Draftable s x (lot p t) := by
  obtain ⟨c,h₁⟩ := h.bound
  filter_upwards [shoal g l h.toShoal,burst h.regular,burst h₁] with t e a b
  exact ⟨e,h.white,a,c,b⟩

abbrev stamp (a : Stamp (R.machine M)) (t : R.T) : Stamp M where
  mark := a.mark ∘ Prod.mk t
  aux i := a.aux (t,i)

theorem lies (h : a.Lies (withPad R s q)) :
    ∀ᶠ t in R.U.f, (stamp a t).Lies s := by
  obtain ⟨c,h₁⟩ := h.scale_bound
  filter_upwards [Turret.allowed_out (s:=s) h.allowed,burst h.mark,
    Turret.buffered_out h.spare,burst h₁] with t e d g l
  exact ⟨e,d,g,c,l⟩

theorem balanced (h : Stamp.Balanced (withPad R s q) a b) :
    ∀ᶠ t in R.U.f, Stamp.Balanced s (stamp a t) (stamp b t) := by
  filter_upwards [lies h.1,lies h.2.1,burst h.2.2] with t e f g
  exact ⟨e,f,g⟩

theorem payload (h : a.Fits (withPad R s q) p) :
    ∀ᶠ t in R.U.f, (stamp a t).Fits s (lot p t) :=
  burst h

abbrev tape {u v} (f : Tape (R.machine M) u v) (t : R.T) :
    Tape M (lot u t) (lot v t) :=
  fun i => f (t,i)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel
