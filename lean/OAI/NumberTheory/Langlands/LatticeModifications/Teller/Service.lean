module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PierLaw.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Saddle

/-!
# Steering to unary service
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Supply Wall Emission Lab

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Counter S F} {b : x.Buttons} {j : ℕ → ℕ}
    {D : Deposit (m.station U F) (x.wide p m) P}
    [DayLaw] [Forge.DialLaw] [LoginLaw] [PierLaw]

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

lemma Deposit.Fits.service [Serre.Available.{0}]
    (h : D.Fits b j) : D.Served (F.light j) := by
  obtain ⟨o,d,z⟩ := PierLaw.pad h
  refine ⟨o.keystone,o.berth,d,o.exterior,o.sent,z,?_⟩
  have sa := h.canonical (A := F) Finset.Subset.rfl
  obtain ⟨L⟩ := (LoginLaw.logins ..).dawn z
  refine ⟨(h.welcome L).link sa.slider sa.bare ?_
    h.age.choose_spec.polished.toStocked o.berth.polished.toStocked
    ?_ ?_ (north_route P F.rays)⟩
  · simpa only [inv_one] using sa.along
  · rw [north_plain]
    exact F.window_covers
  · rw [north_plain,F.window_route,F.route_self]
    exact .of_maps (fun _ hx => hx)

theorem depositLaw : DepositLaw where
  served := Deposit.Fits.service

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
