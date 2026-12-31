module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Letter.Fuse
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Generate
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Propagating apartness to thick support
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Collapse Lab PIT Wall Chord Teller

open CategoryTheory.Limits Denouement

namespace Till

variable {σ : Type} {L : Lab σ} {d : Direction L}
    {T : Till d} {n : ℕ}

lemma Ready.dark [Price.InitialAPI] (h : T.Ready n) (r : List d.desk.E)
    (dark : ∀ X, Joint T.sp r X → T.home.P.χ X = 0) (X) (x : Joint T.sp r X) :
    IsZero X := by
  let g := h.law.action.liftId
  change Joint g.Supported r X at x
  obtain ⟨l,x,le⟩ := Lift.power_list x
  obtain ⟨z,hz,m⟩ := climb h (fun _ e => e) l one_pos
  let P := T.home.P.price z
  let i : g.Lens := ⟨P,P,⟨g.exact_F, fun _ => rfl, fun _ _ b => b, fun _ _ b => b⟩⟩
  have t : ∀ e ∈ l, i.Toll e 1 := fun _ b => i.toll_of_target (m _ b).low
  refine i.induction t IsZero (δ := 1/2) (by norm_num) ?_
    (fun _ _ _ _ cut _ _ _ u v => v.of_iso (cut.2.2.iso₂ u).some) X x
  intro a b Y ab hi y kill
  by_contra w
  obtain ⟨_,_,p,_⟩ := P.sector ab (by linarith) y.1 y.2 w
  have e : P.Z Y = 0 := (h.bench.charge hz _).trans (by rw [dark Y (le _ kill), map_zero])
  simp [e] at p

lemma Valid.apart_zero [Price.InitialAPI] (h : T.Valid n) {e f} (a : d.desk.apart e f)
    (X) (u : T.sp e X) (v : T.sp f X) : IsZero X :=
  h.toReady.dark [e,f] (fun _ y => h.register.laws.apart a _ y.1 y.2.1) X ⟨u,v,trivial⟩

end Till

namespace Denouement.Letter

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {n : ℕ}

variable {a : b.feasible} (h : Letter b n a .full)
include h
variable {s : P.dir.desk.Script}

lemma inscribed (e : P.dir.desk.Sound s) {r f}
    (q : P.dir.desk.Formula s r f) (X)
    (x : Joint (b.till a).sp r ((look b a .full).obj X)) :
    charge b a .full s X = Venue.symbol f ((b.scene.sec .full).P.χ X) := by
  have q' : P.dir.desk.Formula s (P.dir.desk.top :: r) f :=
    q.mono (fun _ i => ⟨_,List.mem_cons_of_mem _ i,Dom.refl _⟩)
  rw [charge,DMap.collect_apply,inv_one,one_smul,Register.pay,
    h.valid.register.laws.formula e (h.valid.register.reads e) q'
      (by simp) _ ⟨h.valid.top _,x⟩]
  have t := h.leg.writer (Venue.staffed h.bench) h.licensed (Venue.symbol f) X
  rw [Venue.promote_id,one_smul] at t
  exact t

lemma tariff [Price.InitialAPI] (e : P.dir.Eligible s)
    {z} (hz : z ∈ P.footing.cone.tube) :
    ∃ k, 0 ≤ k ∧ ∀ X, ‖charge b a .full s X‖ ≤ k * ((b.scene.sec .full).P.price z).mass X := by
  have hb := h.license.safe.maps_closed ((orthant σ).tube_subset_ctube (orthant σ).base_mem)
  have z' := P.footing.cone.tube_subset_ctube hz
  obtain ⟨u,hu,t⟩ := (mem_tube.mp hz).exists_fitsC (P.dir.old (orthant σ).base - z)
  obtain ⟨k,w⟩ := ((h.through e).widen h.bench z' hb hu.le t).bound
  refine ⟨max k 0,le_max_right ..,fun X => ?_⟩
  have i := w.mono h.bench z' (le_max_left k 0) X
  rw [h.bench.fare_eq hz] at i
  exact i

end Denouement.Letter
end OAI.NumberTheory.Langlands.LatticeModifications
