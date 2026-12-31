module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Boot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
Pulse inversion via local launch.
-/

open Program
open scoped Ac

lemma levelB {n} : level (⊥ : Vtx n) = 0 := by simp [level]

lemma levelT {n} : level (⊤ : Vtx n) = n := by simp [level]

section
variable {i : I} (A : Tokens) (g : M.Mask i → EntryCoin M i A)

def pulseCar (j : M.Mask i) :
    Car (M.R i) (M.bench i).A (deg A) (tUnit _) (tUnit _) :=
  Car.mk (g j ≫ₐ (M.bench i).F.map (tLUnit _).inv)

/-- Single-year hop for Pulse.motion. -/
@[instance_reducible]
def pulseHop : Hop M i 1 := {
  ped := tUnit _
  gain := fun v => if v 0 then deg A else 0
  act := fun j v w _ =>
    if h : v 0 = w 0 then
      (Car.pure _ _ (aid _)).regrade (by rw [h, sub_self])
    else if hw : w 0 = true then
      (pulseCar A g j).regrade (by rw [hw] at h; simp [hw,h])
    else 0 }

lemma soundHop : (pulseHop A g).Sound := by
  have idt (j v) : (pulseHop A g).walk j (le_refl v) = Ent.id _ _ _ := by
    rcases vbit v with rfl|rfl <;> rfl
  refine ⟨?_,rfl,idt,?_⟩
  · change (M.bench i).rank (tUnit _) = _
    simp
  · intro j v w u h k
    rcases vbit w with rfl|rfl
    · obtain rfl := le_bot_iff.mp h
      rw [idt, Ent.id_seq]
    · obtain rfl := top_le_iff.mp k
      rw [idt, Ent.seq_id]

lemma widthHop : (pulseHop A g).HasWidth A.width := by
  intro v
  rcases vbit v with rfl|rfl
  · rw [show (pulseHop A g).gain ⊥ = 0 from rfl,levelB,zero_smul,undeg_zero]
    exact ⟨deg_empty,Tokens.width_empty⟩
  · rw [show (pulseHop A g).gain ⊤ = deg A from rfl,levelT,one_smul,undeg_deg]
    exact ⟨rfl,rfl⟩

end

namespace Word
variable (x : Word e) (g : Pulse M x.text)

@[instance_reducible]
def launcher : Launch M D := ⟨1,x.tag,Pulse.motion g⟩

lemma legal_launcher (b : e.Basic) (h : e.Switch x.tag g) {v w} (d : v ≤ w) :
    e.loom.Legal ((x.launcher g).board.map d) := by
  rcases vlt d with rfl|⟨rfl,rfl⟩
  · have w : (x.launcher g).board.map d = MX.id _ _ := by
      refine MX.ext fun i j => Mat.ext ?_
      rintro ⟨⟩ ⟨⟩
      rw [MX.id_val,Mat.id_same]
      exact (soundHop _ (g i)).id ..
    rw [w]
    exact ⟨MX.uses_id,b.good.id _⟩
  · exact h.legal

lemma launcher_local (b : e.Basic) (h : e.Switch x.tag g) :
    (x.launcher g).Local e where
  sound := by
    filter_upwards [x.ok.width] with i w
    exact ⟨soundHop _ (g i), (show _ = (x.launcher g).fee.year i from w) ▸ widthHop _ (g i)⟩
  width := x.ok.approaches
  usage := by
    refine x.own.of (.of_forall fun i _ m => ?_)
    obtain ⟨v,_,m⟩ := Finset.mem_biUnion.mp m
    rcases vbit v with rfl|rfl
    · change _ ∈ undeg 0 at m
      simp at m
    · rwa [show ((x.launcher g).q i).gain ⊤ = deg _ from rfl, undeg_deg] at m
  support d := (x.legal_launcher g b h d).1
  guard d := (x.legal_launcher g b h d).2
  motion := h.pulses

lemma boot_pulse [RoofLaw] {c : Course e} {flat} (a : c.Basics flat) (b : e.Basic)
    (k : e.Even flat x.tag) (h : e.Switch x.tag g) :
    Boot c e.unit x.pkt (Pulse.shot g) := by
  have l := x.launcher_local g b h
  have i : c.invites (x.launcher g) :=
    a.pulse _ (candidate b l) k (candidate b l).runs
  refine (boot (launch_runs b l) (launch_null b l i)
    (fun _ => acted_launch_null b l a.toStable i)).of_heq ?_ ?_ HEq.rfl
  · refine Sheet.ext rfl ?_
    change level (⊥ : Vtx 1) • x.tag = 0
    rw [levelB,zero_smul]
  · refine Sheet.ext rfl ?_
    change level (⊤ : Vtx 1) • x.tag = x.tag
    rw [levelT,one_smul]

end Word

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
