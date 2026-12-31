module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Vista
public import OAI.NumberTheory.Langlands.LatticeModifications.Optics

/-!
# The eventual portal equation

Fix a deck reading a unary stage, so on marked pairs one can recover
a vertical fee from that stage at a projected label, on the first string.
We want recovery at the *second* string if using the second projection.
Dome stationarity on the deck, in a fixed season, implies the recovery
whenever the two strings are sufficiently close. Thus it works in all
sufficiently high seasons.

This argument avoids hypotheses on unary stages over arbitrary labels.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}

lemma Airspace.Valid.eventually_ball {a : Airspace s} (h : a.Valid) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ {x}, a.holds n Ω x →
      a.single x.2 ∈ a.scene.ball (a.single x.1) r := by
  have e := (h.tendsto_start.atTop_div_const a.fan.W_pos).eventually
    (eventually_ge_atTop (max r 0))
  filter_upwards [e] with n hn
  intro x hx
  refine Scene.Near.mono hx.2 (fun i j => ?_)
  exact (le_trans (le_max_left ..) hn).trans
    (le_mul_of_one_le_left (le_trans (le_max_right ..) hn)
      (Nat.one_le_cast.mpr (a.fan.vec i j).pos))

namespace Summit

variable [Vent] [r : Roofs] [v : VentLaw]
variable {σ : Summit t Ω} (valid : t.Valid) {b : Bool} {Y : t.D.Rig} {i}
    (u : σ.Deck b Y i)
include valid r v

/-- Reading at leg `b`, still on the first string. -/
private lemma from_left {n} (hn : t.fan.P ≤ n)
    {x y} (hx : (t.air.season n).Fits x y) (d α) :
    (σ.X i).dome.read (t.air.season n) d x y (u.transplant.fee α) =
      Y.M.read Y.r t.air.t x ((σ.view b).project d) α :=
  (u.read (valid.season hn) d hx α).trans
    (DFunLike.congr_fun (Y.M.read_relabel Y.r (σ.view b) t.air.t x d) α)

include u in
/-- Near pairs force the deck to read the same on both strings. -/
private lemma follow :
    ∃ r, ∀ (d) {x y : t.air.scene.Strings},
      y ∈ t.air.scene.ball x r →
        Y.M.read Y.r t.air.t x ((σ.view b).project d) =
          Y.M.read Y.r t.air.t y ((σ.view b).project d) := by
  obtain ⟨r,hr⟩ := ((σ.X i).excellent.stationary (valid.season le_rfl)).plateau
  refine ⟨r, fun d x y p => LinearMap.ext fun α => ?_⟩
  let e := t.air.season t.fan.P
  have diag (z : e.C.Strings) : e.Fits z z := Fan.Link.refl z
  rw [← from_left valid u le_rfl (diag x),← from_left valid u le_rfl (diag y)]
  have same := (hr (x := Scene.twice x x) (diag x) (Scene.twice y y)
    (Scene.duo_ball.mpr fun c => by cases c <;> exact p)).2.2 d
  exact DFunLike.congr_fun same.symm _

set_option backward.isDefEq.respectTransparency.types false in
lemma Reads.sighted (h : σ.Reads) : σ.Sighted := by
  intro b Y i u α
  obtain ⟨r,g⟩ := follow valid u
  filter_upwards [eventually_ge_atTop t.fan.P,valid.air.eventually_ball (Ω := Ω) r]
    with n hn e
  intro x hx
  obtain ⟨d,m⟩ := Spire.Gateway.exists_marks hx.1
  rw [h hn hx m]
  refine (from_left valid u hn hx.2 _ _).trans ?_
  change Y.M.read Y.r t.air.t (t.air.single x.1) _ α =
    Y.M.read Y.r t.air.t (t.air.single (aim b x))
      ((l.setting Unit).etch (fun _ => (aim b x).label)) α
  have diag : t.air.single (aim b x) ∈ t.air.scene.ball (t.air.single x.1) r := by
    cases b
    · exact t.air.scene.mem_ball _ _
    · exact e hx
  rw [g _ diag,σ.leg,show Plaque.Geo.Track.leg b d = fun _ => (aim b x).label from
    funext (fun ⟨⟩ => by cases b; exact m.left; exact m.right)]

end Summit
end OAI.NumberTheory.Langlands.LatticeModifications
