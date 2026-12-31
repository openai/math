module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Daybreak
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blueprint.Tailor

/-!
# Refilling with markers early
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Filter

variable {I : Type}

theorem Station.refills_struck {s : Station I} {l}
    (h : Daybreak s.U s.K s.F l) {b : ℕ} (lt : b < s.batch)
    (st : ∀ᶠ i in s.U.f, ∀ A, (s.K i).Struck s.F b A → s.starts i A)
    (trim : ∀ A, RoleSpare s.U A → s.trim A) :
    s.Refills := by
  intro w f pw A r
  let p : Blueprint := ⟨0,w,some b⟩
  obtain ⟨j,d,m⟩ := ManyRoles.univ.drawer h.growing h.has (Pocket.const h.growing b) r
  have u : Blueprint.Reaches s.U s.K s.F l _ j :=
    ⟨h.growing,h.has,d.role,d.mem⟩
  let a : Keys (p.n+1) 1 := ⟨0,⟨0,by decide⟩⟩
  have g : ∀ᶠ i in s.U.f, p.Supplies s.F (l i) (j i) (s.K i) 1 := by
    filter_upwards [u.supplies (p:=p) f pw,
      h.growing.eventually (p.tendsto_cap.eventually (eventually_ge_atTop 1))]
      with _ g k using g 1 k
  let Y i := p.chip s.F (l i) (j i) 1 a
  have v := (u.reserve_usage p).mono (B := Y) (g.mono fun _ g => (g.chip_ok a).inside)
  have spare := v.spare.roleSpare
  refine ⟨Y,spare,⟨v.toAllowed,?_,trim _ spare,?_⟩,?_⟩
  · filter_upwards [g,st] with _ g s
    exact ⟨(g.chip_ok a).plain,s _ ((g.chip_ok a).batch rfl)⟩
  · filter_upwards [g] with _ g
    simpa [mesh] using (g.chip_ok a).width
  · filter_upwards [g,m,h.breaks] with _ g m e
    refine ⟨m.mono_right (g.chip_in a),fun z t a' gate => ?_⟩
    exact (e.before t a' (fun n => lt.trans_le (gate n)) _).mono (g.chip_in a) (fun _ x => x)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
