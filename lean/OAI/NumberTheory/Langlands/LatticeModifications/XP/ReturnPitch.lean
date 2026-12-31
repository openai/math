module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.ReturnShore
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DockWalk

/-!
# Returning pitch through a dock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open scoped Ac
open Filter
open Supply
open scoped Topology
open PIT Emission Podium
variable {κ : ℕ}

open Stamping
section

variable {I : Type} {s : Station I} {M : Machine I} {b d k : ℕ}
  {punch : Brand M} {w : Qty} {z : ℚ}

lemma part_word {N : Ac.{0}} [Tensor N] {α : Type} {r : Graded N Grade}
    {p : Stamping.Ticket r α} {m B} {x : Turns r B} {W : Tokens → Prop}
    (h : Pressed p m x)
    (unit : W ∅) (mul : ∀ {A B}, W A → W B → W (A ∪ B))
    (base : ∀ {i A v}, p i A v → W A) (a) : W (B a) := by
  have u {i A v} (h : p i A v) (b) : W (pay A b) := by
    cases b
    · exact unit
    · exact base h
  induction h with
  | idle => exact unit
  | jewel _ h => exact u h _
  | add _ _ h c w =>
    rw [← (c a).eq]
    exact mul w (u h _)

lemma Pitched.canUse {Y : Fin (d+1) → I → Tokens}
    {E : Battery M} {f : ∀ j, StepOp (Y j) E}
    (h : Pitched s b punch d k w z f) (a) : Allowed s.U s.K s.F (Y a) where
  valid := h.armed.mono fun i hi =>
    part_word (W := (· ⊆ (s.K i).tokens)) hi (Finset.empty_subset _)
      (fun u v => Finset.union_subset u v) (fun h => h.1) a
  fits := by
    filter_upwards [h.armed] with i hi
    refine part_word (W := fun A => A.Fits s.F) hi (by simp [Tokens.Fits]) ?_
      (fun h => h.2.1) a
    exact fun u v =>
      ⟨fun t ht => (Finset.mem_union.mp ht).elim (u.1 t) (v.1 t),
        fun t ht => (Finset.mem_union.mp ht).elim (u.2 t) (v.2 t)⟩
end

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}
  {c : Calendar x b y} {F : Face} {m : S.Records} {n : T.Records} {p : ℝ}
  {a : ℚ} {t : Narrow x} {u : Narrow y} {d : ℕ}
  {w : Qty} {z : ℚ} {k : ℕ} {Y : Fin (d+1) → I → Tokens}
  {E : Battery (x.machine m)} {f : ∀ j, StepOp (Y j) E}

namespace DialAccord

lemma press (h : DialAccord κ c F m n p) (r : Twinkles c F t u m n)
    (l : Pitched (stand κ m U F) κ (t.punch m) d k w z f) :
    ∀ᶠ i in U.f, ∃ v : ∀ j, Turns ((y.machine n).R j) (fun e => Y e i),
      (∀ hi, ((c.dock m n F).grade i hi).MixerRel (Forge.mixer f i) v) ∧
      ∀ᶠ j in (b.over i).f, Pressed
        (fun _ => spark (stand κ n V F) κ (u.punch n) w z j) (fun _ => k) (v j) := by
  filter_upwards [h.safe.good, r, l.armed,
    b.assemble (P := fun i j => m.kit i = n.kit j) |>.mp h.kit] with i hi ri arm kit
  refine (Lens.Grade.matchPressed (g := (c.dock m n F).grade i hi)
    (p' := fun j _ => spark (stand κ n V F) κ (u.punch n) w z j) ?_ arm).imp
      (fun _ hv => ⟨fun _ => hv.1, hv.2⟩)
  rintro _ A v ⟨sub, fits, plain, eq, strike, rank, punched⟩
  obtain ⟨v', rel, ok⟩ := (ri hi).spark z A sub fits plain v punched rank
  refine ⟨v', rel, ?_⟩
  filter_upwards [kit, ok] with j kj hj
  change (stand κ m U F).K i = (stand κ n V F).K j at kj
  exact ⟨kj ▸ sub, fits, plain, eq, kj ▸ strike, hj.2, hj.1⟩

lemma pitched (h : DialAccord κ c F m n p) (r : Twinkles c F t u m n)
    (l : Pitched (stand κ m U F) κ (t.punch m) d k w z f) :
    ∃ E' : Battery (y.machine n), ∃ g : ∀ j, StepOp (Y j ∘ b.base) E',
      (c.dock m n F).Signs f g ∧ Pitched (stand κ n V F) κ (u.punch n) d k w z g := by
  have (i) (j) : Nonempty (Turns ((y.machine n).R j) (fun e => Y e i)) :=
    ⟨⟨0, fun _ => 0⟩⟩
  obtain ⟨v, hv⟩ := U.eventually_exists.mp (h.press r l)
  refine ⟨fun j => (v (b.base j) j).C, fun e j => (v (b.base j) j).send e,
    ?_, ?_, b.tendsto.eventually l.disj, repeat_spare b l.spare⟩
  · filter_upwards [hv] with i hi ok
    obtain ⟨c, hc⟩ := hi.1 ok
    refine ⟨fun j => (v i j).C, c, fun e j => (v i j).send e, hc, ?_⟩
    filter_upwards [b.back i] with j ji
    subst i
    exact ⟨rfl, fun _ => .refl _⟩
  · apply b.eventually_iff.mpr
    filter_upwards [hv] with i hi
    filter_upwards [hi.2, b.back i] with j hj ji
    subst i
    exact hj

lemma pitch (h : DialAccord κ c F m n p) (r : Twinkles c F t u m n)
    (v : Pitch (stand κ n V F) κ (u.punch n) d a (u.duo F a n)) :
    Pitch (stand κ m U F) κ (t.punch m) d a (t.duo F a m) := by
  intro k w z hk live Y E f l
  obtain ⟨_, g, sign, g'⟩ := h.pitched r l
  exact h.safe.walks ⟨rfl, (r.version a).cut⟩ sign l.canUse (v k w z hk live g g')

theorem pledge (h : DialAccord κ c F m n p) (s : DialSurface κ t U F a m)
    (r : Twinkles c F t u m n) (c' : Plashes c F t u m n)
    (v : Pledge (stand κ n V F) κ (u.punch n) d a (u.duo F a n)) :
    Pledge (stand κ m U F) κ (t.punch m) d a (t.duo F a m) where
  flat := s.flat
  rates := h.rates r v
  sales := h.sales r v s c'
  quotes := h.quotes r v.quotes
  mints := s.mints
  pitch := h.pitch r v.pitch

end DialAccord

theorem returns : Returns :=
  fun h => ⟨fun s => h.dial.pledge s.dial, fun r s v => h.dial.limit r s v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP
