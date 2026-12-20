module
public import OAI.NumberTheory.RankCircuits.EC.FiniteMetric
public import OAI.NumberTheory.RankCircuits.EC.ArchMetric

/-!
# Existence of the metric
-/

public section

namespace OAI.NumberTheory.RankCircuits.EC.Model

theorem exists_geo (E : Model) : ∃ G : Geo, G.toModel = E := by
  obtain ⟨A,a⟩ := E.arch_metric
  let B := |(discriminant E.a E.b : ℝ)|^2
  obtain ⟨N,n⟩ := exists_nat_gt (max A B)
  let C := N + E.a.natAbs + E.b.natAbs + 1
  have large : max A B ≤ C := n.le.trans (by exact_mod_cast show N ≤ C by unfold C; omega)
  have ex (w) : ∃ q d, E.MetricAt w C q d := by
    cases w with
    | inf g =>
      obtain ⟨q,d,m⟩ := a g
      exact ⟨q,d,m.mono ((le_max_left ..).trans large)⟩
    | fin e =>
      obtain ⟨q,d,m⟩ := E.finite_metric (.fin e)
      exact ⟨q,d,m.mono ((le_max_right ..).trans large)⟩
  choose q d met using ex
  exact ⟨{
    toModel := E
    delta := d
    logN := q
    metric w := (met w).metric
    quadratic w := (met w).quadratic
    Cgeo := C
    Cgeo_pos := Nat.succ_pos _
    coeff := by unfold C; omega
    x_metric w := (met w).x
    arch_upper g := (met (.inf g)).upper
    arch_lower g := (met (.inf g)).lower

    x_exact e P hp h := by
      rw [← World.v_fin] at h ⊢
      have x := E.rho_x (.fin e) hp
      rw [(met (.fin e)).exact P (h.imp_right (fun h ↦ by mist only [h,x]))]
      exact x
  }, rfl⟩

end OAI.NumberTheory.RankCircuits.EC.Model
