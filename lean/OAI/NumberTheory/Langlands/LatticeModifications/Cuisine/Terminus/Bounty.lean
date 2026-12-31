module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Depot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Sparse
public import OAI.NumberTheory.Langlands.LatticeModifications.Economy
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue
import OAI.NumberTheory.Langlands.TerminusInk

/-!
# Paid seats

Before any earnings agreement, seat the chamber and compute
uniformity at exact wage poses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide XP Stereo
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I Z : Type} {t : Twin} {wide : Qty → Prop}
variable [GeneralizedBooleanAlgebra Z]

section Lot
variable {x : Lot K I} {w : Wage x.U x.v.lamp Z}
variable (X : Bank x t w.recipe wide) (h : Circulates x t wide w)
include X h

private theorem seat_bank
    (pose : ∀ {q b}, w.pose q b → 0 ≤ b ∧ ∀ {b'}, 0 ≤ b' → b' ≤ b → w.pose q b')
    (floor : ∀ {q b}, w.pose q b → ∀ {a}, Fleet x t q a → w.cut q 0 a = ⊤)
    (anti : ∀ {q b b'}, w.pose q b → w.pose q b' → ∀ {a}, Fleet x t q a →
      b' ≤ b → w.cut q b a ≤ w.cut q b' a) :
    Wage.Seats x.hedge.st w where
  worth := ⟨_,X.worth⟩
  white p := X.white (h.wide p)
  nonneg p := (pose p).1
  below p := (pose p).2
  full p a := X.full h p a
  sends p a p' a' := by
    obtain ⟨_,earn,-⟩ := X.live
    exact earn.sends (h.wide p) a (h.wide p') a'
  openCut p a := floor p (X.tandem a _ _)
  anti p a n l := anti p ((pose p).2 n l) (X.tandem a _ _) l
  moves p a b := h.carries p a p b le_rfl

theorem Bank.even : Wage.Even x.hedge.st w := by
  let : x.hedge.st.U.CI := X.ci
  obtain ⟨_,earn,-⟩ := X.live
  apply Wage.even X.av (fun p => earn.earns (h.wide p))
  intro _ _ _ _ _ _ _ _ _ p a b
  exact (X.regular_mark (h.wide p) (h.steady p)).equal X.toGeo a b

end Lot

variable {σ : Theme I} {x : Years K σ} {p : x.Buttons}
variable {U : UFrame I} {m : σ.Records} {u : Narrow x}
variable {k : ℚ} {s : ℕ → ℕ} {r : Recipe U (x.lamp m) Z}

local notation "loc" => x.harbor U t.face m

private theorem seat_salary {S T : Finset ℕ} {pose : Qty → ℚ → Prop}
    (h : Tide.Ready U p s t m)
    (d : Adapted t S T)
    (poses : ∀ {q b}, pose q b → 0 ≤ b ∧ ∀ {b'}, 0 ≤ b' → b' ≤ b → pose q b')
    (inc : ∀ q b, pose q b → wide q)
    (fit : ∀ q b, pose q b → opening t.face S k q b)
    (X : Bank loc t r wide)
    (back : u.Backed U (t.face.onSlots S) k m p s)
    (sig : Signal u U t.face m S k) :
    let w := salary u U t.face m S pose r
    Wage.Seats (m.station U t.face) w ∧
      Wage.Uniform (m.station U t.face) w ∧ Wage.Even (m.station U t.face) w := by
  have split := d.split h
  have c : Account u U t.face m S T pose := ⟨split,k,sig,fit⟩
  have circ := c.circulates X.toGeo r d inc
  refine ⟨?_,fun pose a b Ω => Bank.uniform_share X circ Ω pose a b, Bank.even X circ⟩
  obtain ⟨_,sa⟩ := sig.salad
  have pledge := back.choose_spec.lit.pledge
  apply seat_bank X circ poses
  · intro q b _ a fleet
    have pair := d.duo fleet
    have sw := Solo.sharp (split.swarm pair)
    change (((u.duo (t.face.onSlots S) k m).hi 0).salad U).peel S q a = ⊤
    rw [pledge.flat.zero,Portion.peel]
    erw [sa.top sw,Mor.push_top]
    exact (split.mealIso pair).epic.range
  · intro q b b' pq pq' a fleet le
    have sw := Solo.sharp (split.swarm (d.duo fleet))
    have o := pledge.rates.anti (fit q b pq) (fit q b' pq')
      (by change 0 ≤ b - b'; exact sub_nonneg.mpr le) false
    exact (mealMap _ _ _).push_mono (sa.order sw o)

variable {F G : Face} {l : Bay F} {o : Bay G}

omit [Serre.Available] in
theorem adapted_avenue (good : t.Good) (a : Avenue t.face wide l o) :
    Adapted t (lane l) (lane o) := by
  have eq := good.slots.symm.trans a.lanes
  have rule (i : ℕ) : (i = t.x ∨ i = t.y) ↔ (i = l.hub.1 ∨ i = o.hub.1) := by
    simpa [lane] using Finset.ext_iff.mp eq i
  have le := (rule _).mp (Or.inl rfl)
  have ri := (rule _).mp (Or.inr rfl)
  rcases le with e|e <;> rcases ri with f|f
  · exact False.elim (good.ne (e.trans f.symm))
  · exact Or.inl (by rw [e,f]; exact ⟨rfl,rfl⟩)
  · exact Or.inr (by rw [e,f]; exact ⟨rfl,rfl⟩)
  · exact False.elim (good.ne (e.trans f.symm))

/-- Salary seated at the given bay (it need not be the left one). -/
theorem seats [Coast] (law : Whistle)
    (h : Tide.Ready U p s t m)
    (a : Avenue t.face wide l o)
    (live : Tide.Live (m.station U t.face) r wide)
    (sw : Switching (m.station U t.face) t r wide)
    (back : u.Backed U F k m p s) :
    let w := salary u U t.face m (lane l) (Aim wide l k) r
    Wage.Seats (m.station U t.face) w ∧
      Wage.Uniform (m.station U t.face) w ∧ Wage.Even (m.station U t.face) w := by
  have pos := back.choose_spec.lit.pos
  have b : u.Backed U (t.face.onSlots (lane l)) k m p s := by rw [a.fx]; exact back
  have d := adapted_avenue h.good a
  obtain ⟨X⟩ := bank h.xy (fun _ => a.white) live sw
  apply seat_salary h d _ (fun _ _ g => g.wide) _ X b (law (d.primed h) b)
  · exact fun g => ⟨g.nonneg,g.lower⟩
  · intro q fee g
    rw [opening,a.fx]
    exact (g.project a).live a.run pos

theorem flavor (law : Whistle)
    (h : Tide.Ready U p s t m)
    (a : Avenue t.face wide l o)
    (back : u.Backed U F k m p s)
    (q b) (g : Aim wide l k q b) :
    ∃ c, Flavor ((m.station U t.face).onSlots (lane l))
      (((u.duo F k m).hi b).salad U)
      (q.onSlots (lane l)) c := by
  have pos := back.choose_spec.lit.pos
  have d := adapted_avenue h.good a
  have bkd : u.Backed U (t.face.onSlots (lane l)) k m p s := by rw [a.fx]; exact back
  have w : opening t.face (lane l) k q b := by
    rw [opening,a.fx]
    exact (g.project a).live a.run pos
  exact (law (d.primed h) bkd).eligible.flavor w

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
