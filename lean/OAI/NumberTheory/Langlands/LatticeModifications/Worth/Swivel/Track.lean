module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Arrival

/-!
# Following a link into the stationary scene

A sufficiently late raw link transports via `back` at each fixed
depth. Work with an airspace re-tagged by the actual pair, so all
profile-dependent types remain definitionally equal.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel

open Wall Wall.Scene FieldSetup FieldSetup.Scope Campaign Filter

section
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

private lemma high (w : S.Depths) : ∃ d, w ≤ .const d := by
  let g (i : Σ i, (S.profile i).BoxIdx) := w i.1 i.2
  obtain ⟨d,hd⟩ := (Set.finite_range g).bddAbove
  exact ⟨d,fun i j => hd (Set.mem_range_self (f := g) ⟨i,j⟩)⟩

private lemma follow {C D : Scene S F} {x : C.duo.Strings} {y : D.duo.Strings}
    {d : ℝ} {w : S.Depths} (hw : w ≤ .const d) (h : CrossNear (.const d) x y)
    (hx : C.Near w (mate x false) (mate x true)) :
    D.Near w (mate y false) (mate y true) := by
  have hm (b) : CrossNear w (mate x b) (mate y b) := .mono
    ⟨fun i => h.lat (b,i), fun i => h.aux (b,i)⟩ hw
  exact ((hm false).symm.trans (hx.crossNear.trans (hm true))).near

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {s : Spire l}
  {r : Station I l y} {A : Badges} {a : Airspace s} (h : Swivel r A a)

private lemma retag {v : Venue l y} (x : v.Pose A.slots)
    {t Ω} (hx : x.Linked s.x s.y s.w t Ω)
    {d : ℝ} (hd : a.fan.depths t ≤ .const d)
    {C} (hc : h.view.Sees (Q := a.shape.duo) v C) {z : a.scene.duo.Strings}
    (hz : CrossNear (.const d) (hc.strings h.views.mem x) z) :
    a.fan.Link a.scene t (mate z false) (mate z true) := by
  let s' : Spire l := {s with q := h.quake v false}
  have twin : v.quake s.y = v.quake s.x := by
    obtain ⟨_,_,_,_,_,e,_⟩ := hx
    exact e
  have st : s'.Stays v := ⟨h.tagged v false, twin.trans (h.tagged v false)⟩
  let b : Airspace s' := ⟨a.balanced,a.fan,a.t⟩
  have hb : b.Valid :=
    ⟨⟨h.valid.sane.diff,h.valid.sane.ordinary,h.valid.sane.native⟩,
      h.valid.nonzero,h.valid.small,h.valid.speed⟩
  let x' : v.Pose s'.slots := x.restrict (le_of_eq h.slots.symm)
  have lnk : x'.Linked s'.x s'.y s'.w t Ω :=
    (Venue.Pose.linked_restrict _ s'.x_mem s'.y_mem).mpr hx
  have link' := (hb.link_iff ..).mpr ((st.linked_iff x' t Ω).mp lnk).2
  have sh : h.view.Shows v (fun _ => s'.q) := by
    rintro ⟨_|_, _⟩
    · exact st.x
    · exact st.y
  obtain rfl : C = b.scene.duo := hc.eq sh.sees
  have e : hc.strings h.views.mem x = b.pair (st.pair x') := by
    apply funext
    rintro ⟨_|_, ⟨⟩⟩
    · exact sh.strings h.views.mem x (false,())
    · exact sh.strings h.views.mem x (true,())
  rw [e] at hz
  exact follow (C := b.scene) (D := a.scene) hd hz link'

lemma eventually_here {U : UFrame I} (lim : Venue.Limit U A.slots r.v r.v0) (n) :
    ∀ᶠ i in U.f, ∀ (x : r.poses A i) Ω, x.Linked s.x s.y s.w (a.season n).finish Ω →
      h.back i x ∈ (a.season n).here ∧ (a.season n).shortfall (h.back i x) = 0 := by
  obtain ⟨d,hd⟩ := high (a.fan.depths (a.season n).finish)
  filter_upwards [h.watch.back_cross h.views lim h.seen d] with i hi x Ω hx
  have g : (a.season n).inband 0 (mate (h.back i x) false) (mate (h.back i x) true) :=
    ⟨le_rfl,h.valid.radius_pos.le, by
      rw [sub_zero]
      exact h.retag x hx hd (h.watch.sees i) (hi x)⟩
  exact ⟨g.fits,g.bounds.2.antisymm g.bounds.1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel
