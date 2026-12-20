/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Grain
public import OAI.NumberTheory.RankCircuits.HX.Sub

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth
-- Discharge simple moderateness goals.
scoped macro &"score_mod" : tactic =>
  `(tactic| first | assumption | rtrop only | rtrop)

end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Criterion for cuts to make a flag on score set s.
`le` expresses both antitonicity and constancy between scores. -/
structure Grained (f : ℝˢ → V.Sub) (s : Grain G) : Prop where
  le {t u} (h : ∀ x ∈ s, t ≤ x → u ≤ x) : f t ≤ f u
  full {t} (h : ∀ x ∈ s, t ≤ x) : f t = ⊤
  empty {t} (h : ∀ x ∈ s, x < t) : f t = ⊥

structure Flag (V : C.Obj) where
  cut : ℝˢ → V.Sub
  legal : Legal cut
  support : ∃ s, Grained cut s

namespace Flag

structure Within (X : V.Flag) (a b : ℝˢ) : Prop where
  low {t} (h : t ≤ a) : X.cut t = ⊤
  high {t} (h : b < t) : X.cut t = ⊥

abbrev box (X : V.Flag) (a : ℝˢ) := X.Within (-a) a

abbrev On (X : V.Flag) (s : Grain G) := Grained X.cut s

variable {X Y : V.Flag} {s : Grain G} {a b t : ℝˢ}

@[ext] theorem ext (e : ∀ t, X.cut t = Y.cut t) : X = Y := by
  cases X; cases Y; congr; exact funext e

instance : PartialOrder V.Flag where
  le X Y := ∀ t, X.cut t ≤ Y.cut t
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k t := (h t).trans (k t)
  le_antisymm _ _ h k := ext fun t => le_antisymm (h t) (k t)

theorem le_iff : X ≤ Y ↔ ∀ t, X.cut t ≤ Y.cut t := .rfl

theorem grain (X : V.Flag) : ∃ s, X.On s := X.support

theorem antitone (X : V.Flag) : Antitone X.cut :=
  let ⟨_,hx⟩ := X.grain
  fun _ _ h => hx.le fun _ _ k => h.trans k

theorem On.mono (hx : X.On s) {r} (h : s ⊆ r) : X.On r where
  le k := hx.le fun _ w => k _ (h w)
  full k := hx.full fun _ w => k _ (h w)
  empty k := hx.empty fun _ w => k _ (h w)

theorem On.within (hx : X.On s) : X.Within s.lo s.hi where
  low h := hx.full fun _ w => h.trans (Grain.lo_le w)
  high h := hx.empty fun _ w => (Grain.le_hi w).trans_lt h

theorem On.low (hx : X.On s) (h : t ≤ s.lo) : X.cut t = ⊤ := hx.within.low h
theorem On.high (hx : X.On s) (h : s.hi < t) : X.cut t = ⊥ := hx.within.high h

theorem On.ceil (hx : X.On s) (h : t ≤ s.hi) : X.cut (s.ceil t) = X.cut t :=
  le_antisymm (X.antitone (Grain.le_ceil h)) (hx.le fun _ w => Grain.ceil_le w)

theorem On.le_of (hx : X.On s) (k : ∀ t ∈ s, X.cut t ≤ Y.cut t) : X ≤ Y := by
  intro t
  rcases le_or_gt t s.hi with h | h
  · rw [← hx.ceil h]
    exact (k _ (Grain.ceil_mem h)).trans (Y.antitone (Grain.le_ceil h))
  · rw [hx.high h]; exact bot_le

theorem Within.mono (hx : X.Within a b) {c d} (l : c ≤ a) (r : b ≤ d) :
    X.Within c d where
  low h := hx.low (h.trans l)
  high h := hx.high (r.trans_lt h)

theorem box.mono (hx : X.box a) (l : a ≤ b) : X.box b :=
  Within.mono hx (neg_le_neg l) l

theorem On.box (hx : X.On s) : X.box (max (-s.lo) s.hi) :=
  hx.within.mono (by trop) (by trop)

theorem exists_box (X : V.Flag) : ∃ b, G.Mod b ∧ 0 ≤ b ∧ X.box b :=
  let ⟨s,h⟩ := X.grain
  ⟨_,by trop,by trop [s.lo_le_hi],h.box⟩

theorem common (X Y : V.Flag) : ∃ s, X.On s ∧ Y.On s :=
  let ⟨s,h⟩ := X.grain
  let ⟨r,k⟩ := Y.grain
  ⟨s ∪ r,h.mono Grain.subset_union_left,k.mono Grain.subset_union_right⟩

/-! ## Law and constructors -/

def Rep (p : Grain G × (ℝˢ → V.Sub)) (X : V.Flag) : Prop :=
  X.On p.1 ∧ p.2 = X.cut

abbrev space (C : HX G κ) :=
  let t := internalSpace Dyn.{0}
  (t.prod (t.hom C.zoneSpace)).witness

instance : Law V.Flag (space C) := Law.present Rep

instance : AllLegal V.Flag := by
  constructor
  intro X
  obtain ⟨s,h⟩ := X.grain
  have := X.legal
  exact legal_present (R := Rep) (a := (s,X.cut)) (by legal) ⟨h,rfl⟩

section
variable {I : NSA.Obj} [Testable I] {U : I → C.Obj} {x : ∀ i, (U i).Flag}

/-- Characterization of legal families. Does not require legal U. -/
theorem legal_iff (x : ∀ i, (U i).Flag) :
    Legal x ↔ Legal (fun i => (x i).cut) ∧
      ∃ s : I → Grain G, Legal s ∧ ∀ i, (x i).On (s i) := by
  refine (legal_family_present_iff (fun _ => Rep) x).trans ?_
  constructor
  · rintro ⟨p,_,r⟩
    rw [← funext fun i => (r i).2]
    exact ⟨by legal,_,by legal,fun i => (r i).1⟩
  · rintro ⟨_,s,_,r⟩
    exact ⟨fun i => (s i,(x i).cut),by legal,fun i => ⟨r i,rfl⟩⟩

theorem grains (h : Legal x) : ∃ s : I → Grain G, Legal s ∧ ∀ i, (x i).On (s i) :=
  ((legal_iff x).mp h).2

theorem boxes (h : Legal x) : ∃ b, G.Mod b ∧ 0 ≤ b ∧ ∀ i, (x i).box b := by
  obtain ⟨s,_,r⟩ := grains h
  obtain ⟨b,m,p,k⟩ := Legal.exists_mod_bound (f := fun i => max (-(s i).lo) (s i).hi)
    (by legal) (fun i => (s i).lo_mod.neg.max (s i).hi_mod)
  exact ⟨b,m,by trop,fun i => (r i).box.mono (le_of_abs_le (k i))⟩

end

theorem plot_of {I : Probe} {U : I → C.Obj} {x : ∀ i, (U i).Flag} (s : I → Grain G)
    (h : ∀ i, (x i).On (s i))
    (l : Plot (fun i => (x i).cut)) (ls : Legal s := by legal) :
    Plot x :=
  plot_iff_legal.mpr ((legal_iff x).mpr ⟨l.asLegal,s,ls,h⟩)

@[legal] theorem legal_cut : Legal (@cut G κ C) := by
  legal_intro I U hU x hx
  exact plot_iff_legal.mpr ((legal_iff x).mp hx.asLegal).1

def make (s : Grain G) (f : ℝˢ → V.Sub) (h : Grained f s)
    (l : Legal f := by legal) : V.Flag := ⟨f,l,s,h⟩

theorem make_on (s : Grain G) (f : ℝˢ → V.Sub) (h l) : (make s f h l).On s := h

@[legal] theorem legal_make : Legal (@make G κ C) := by
  legal_intro I U hU s hs f hf r hr l hl
  exact plot_of s (fun i => r i) hf

end Flag

/-- Constant-score flag. -/
def const (V : C.Obj) (a : ℝˢ) (ma : G.Mod a := by score_mod) : V.Flag :=
  Flag.make (.single a ma) (fun t => if t ≤ a then ⊤ else ⊥) {
    le h := by
      split
      · rw [ite_eq_left (h a (by simp) ‹_›)]
      · exact bot_le
    full h := ite_eq_left (h a (by simp))
    empty h := ite_eq_right (not_le.mpr (h a (by simp)))
  }

@[legal] theorem legal_const : Legal (@const G κ C) := by unfold const; legal

namespace Flag

@[simp] theorem cut_const (V : C.Obj) (a ma t) :
    (V.const a ma).cut t = if t ≤ a then ⊤ else ⊥ := rfl

instance : Zero V.Flag := ⟨V.const 0 G.mod_zero⟩
instance : Inhabited V.Flag := ⟨0⟩
@[legal] theorem legal_zero : Legal (fun V : C.Obj => (0 : V.Flag)) := by legal

@[simp] theorem const_zero (V : C.Obj) : V.const 0 = 0 := rfl

@[simp] theorem cut_zero (V : C.Obj) (t) :
    (0 : V.Flag).cut t = if t ≤ 0 then ⊤ else ⊥ := rfl

variable {a b : ℝˢ} {ma : G.Mod a} {mb : G.Mod b} {s : Grain G}

theorem on_const (h : a ∈ s) : (V.const a ma).On s :=
  (show (V.const a ma).On (.single a ma) from make_on ..).mono
    (fun _ g => ((Grain.mem_single ma).mp g).symm ▸ h)

theorem on_zero (h : 0 ∈ s) : (0 : V.Flag).On s := on_const h

theorem const_mono (h : a ≤ b) : V.const a ma ≤ V.const b mb := by
  intro t; simp only [cut_const]
  split
  · rw [ite_eq_left (le_trans ‹_› h)]
  · exact bot_le

theorem within_iff (X : V.Flag) (a b)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) :
    X.Within a b ↔ V.const a ma ≤ X ∧ X ≤ V.const b mb := by
  constructor
  · intro h
    constructor <;> intro t <;> rw [cut_const] <;> split
    · rw [h.low ‹_›]
    · exact bot_le
    · exact le_top
    · rw [h.high (not_le.mp ‹_›)]
  · rintro ⟨l,r⟩
    constructor <;> intro t h
    · simpa [h] using l t
    · simpa [not_le.mpr h] using r t

end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
