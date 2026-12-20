module
public import OAI.NumberTheory.RankCircuits.LT.Match.Panel
public import OAI.NumberTheory.RankCircuits.LT.Match.Setup
public import OAI.NumberTheory.RankCircuits.LT.Match.Ray
public import OAI.NumberTheory.RankCircuits.LT.Finite.Law
public import OAI.NumberTheory.RankCircuits.LT.Arch.Law
import OAI.NumberTheory.RankCircuits.LT.Finite.Natural

/-! Disjoint zones and reusable local matching stamps. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

inductive Zone (F : Type) [Field F] [NumberField F] (S : Set Nat.Primes)
  | bad
  | key (j : Key F S)
  | sky (v : Spot F none)

def Zone.places : Zone F S → Set (Place F)
  | .bad => badPlaces F S
  | .key j => {j.loc}
  | .sky v => {v.place}

lemma Zone.sep {i j : Zone F S} (h : i ≠ j) : Disjoint i.places j.places := by
  cases i <;> cases j
  · exact (h rfl).elim
  · exact Key.bad _
  · exact (fin_arch _).mono_left fin_bad
  · exact (Key.bad _).symm
  · exact Key.sep (by rintro rfl; exact h rfl)
  · exact (Key.arch ..).symm
  · exact ((fin_arch _).mono_left fin_bad).symm
  · exact Key.arch ..
  · exact Set.disjoint_singleton.mpr (fun e => by cases e; exact h rfl)

namespace Setup

lemma pad_stamp (p : Setup t S) : Stamp t (badPlaces F S) p.W p.V :=
  ⟨p.padUp.rooted,p.padDown.rooted,p.padMatch⟩

end Setup

private lemma deg_split {r : Row} {w : Spot E r} {v} (e : w.under t.i = v) (hs : t.Split v) :
    v.deg = w.deg := by
  rw [t.deg e, Flight.stretch, ite_eq_left hs, mul_one]

lemma shine_kind {j : Key F S} (hs : t.Split j.v)
    (w : Spot E (some j.p)) (e : w.under t.i = j.v) (k : Kind) :
    shine t w (k.op j) = k.op ⟨j.p,j.mem,w⟩ := by
  have d := deg_split e hs
  have ht : shine t w j.v.T = w.T :=
    Spot.T_nat _ e d _ (continuous_ray t w) (ray_post _ _ e)
  cases k with
  | ball => exact Spot.eK_nat _ e d _ (continuous_ray t w) (ray_post _ _ e)
  | t => exact ht
  | adj => rw [Kind.op, map_star, ht]; rfl

lemma shine_knob {v : Spot F none} (hs : t.Split v)
    (w : Spot E none) (e : w.under t.i = v) (h : Knob) :
    shine t w (h.ade v) = h.ade w := by
  have p := h.push_ade v w t.i e (deg_split e hs)
  simp only [Spot.mapG_place_readG] at p
  exact p

abbrev Letter (t : Flight F E) {r : Row} (v : Spot F r) (τ : Type) :=
  {w : Spot E r // w.under t.i = v} × τ

namespace Zone

def plainRule {j : Key F S} (hs : t.Split j.v) : Rule t (Chan E S) {j.loc} :=
  .word
    (fun i : Letter t j.v Kind => i.2.op ⟨j.p,j.mem,i.1.val⟩)
    (fun i => i.2.op j)
    (shine_word t hs (fun _ => Kind.cell ..) (fun _ _ => Kind.commute ..)
      fun i => ⟨i.1.val,i.1.property, (shine_kind hs _ i.1.property _).symm⟩)

lemma sky_words [Arch.Law] (v : Spot F none) (l : List (Letter t v Knob)) :
    Stamp t {v.place}
      (l.map (fun i => i.2.ade i.1.val)).prod
      (l.map (fun i => i.2.ade v)).prod := by
  by_cases hs : t.Split v
  · exact shine_word (up:=fun i : Letter t v Knob => i.2.ade i.1.val)
      (down:=fun i => i.2.ade v) t hs (fun _ => knob_local ..) (fun _ _ => Knob.commute_ade ..)
      (fun i => ⟨i.1.val,i.1.property, (shine_knob hs _ i.1.property i.2).symm⟩) l
  obtain ⟨w,e⟩ := Spot.under_surjective t.i v
  have eq : (fun i : Letter t v Knob => i.2.ade i.1.val) = fun i => i.2.ade w :=
    funext fun i => congrArg _ (t.nonsplit_unique e hs i.1.property)
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · rw [one_above t e hs]
    apply Local.list_prod
    simp only [List.mem_map]
    rintro _ ⟨_,_,rfl⟩
    exact knob_local ..
  · apply Local.list_prod
    simp only [List.mem_map]
    rintro _ ⟨_,_,rfl⟩
    exact knob_local ..
  · simpa only [List.map_map, Function.comp_def] using
      Arch.Law.match_nonsplit t w v e hs (l.map Prod.snd)

def skyRule [Arch.Law] (t : Flight F E) (S) (v : Spot F none) :
    Rule t (Chan E S) {v.place} :=
  .word _ _ (sky_words v)

variable [FiniteLaw]

def inertRule (p : Setup t S) {j : Key F S} (hs : ¬ t.Split j.v)
    (w : Spot E (some j.p)) (e : w.under t.i = j.v) :
    Rule t (Chan E S) {j.loc} :=
  .once
    ⟨by rw [one_above t e hs]; exact w.eK_local,
      j.v.eK_local, (FiniteLaw.pair t (p.good j.mem) e hs).eK⟩
    w.eK_mul_self j.v.eK_mul_self
    (.land ⟨j.p,j.mem,w⟩)

def keyRule (p : Setup t S) (j : Key F S) : Rule t (Chan E S) {j.loc} :=
  if hs : t.Split j.v then plainRule hs
  else inertRule p hs _ (Spot.under_surjective t.i j.v).choose_spec

lemma key_inert (p : Setup t S) {j : Key F S} (hs : ¬ t.Split j.v)
    {w : Spot E (some j.p)} (e : w.under t.i = j.v) :
    keyRule p j = inertRule p hs w e := by
  have eq := t.nonsplit_unique e hs (Spot.under_surjective t.i j.v).choose_spec
  subst w
  rw [keyRule, dite_eq_right hs]

end Zone

namespace Setup
variable [FiniteLaw] [Arch.Law]

def desk (p : Setup t S) : Desk t (Chan E S) (Zone F S) where
  zone := Zone.places
  sep _ _ h := Zone.sep h
  rule
    | .bad => Rule.fixed p.pad_stamp p.padUp.idem p.padDown.idem
    | .key j => Zone.keyRule p j
    | .sky v => Zone.skyRule t S v

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
