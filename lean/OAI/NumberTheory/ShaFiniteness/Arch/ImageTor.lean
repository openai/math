module

public import OAI.NumberTheory.ShaFiniteness.Arch.ImageMatch
public import OAI.NumberTheory.ShaFiniteness.Arch.Pass

/-!
# Torsion transmission of image flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits EC NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj Param ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : Param} {E : Geo} {D : ActData E u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cells u) (width u s)) (J : ArchKit D.arena)

@[money_unfold] def torStep (u : Param) := 1 / u.L^2

namespace Canvas

omit [FlagTheory] in
lemma tor_fracture {k : ℕ} {C : ℝ} (hk' : seedGrid u ≤ k) (hC : 0 < C) :
    fracture u k C (torRadius u C) ≤ torFlux u := by money

include hm

lemma dist_tor {d k : ℕ} [NeZero d] [NeZero k] {hd : d ∣ u.D} {hk : k ∣ u.D}
    (hb : u.r ∣ k) (hk' : seedGrid u ≤ k) (p : Pattern hd hk)
    {C a : ℝ} (hC : 0 < C) (hb' : ∀ w, |(p.b w : ℝ)| ≤ C)
    (h : LocFits u (width u s) d a (torFlux u) (torRadius u C))
    (hc : 2 * a * u.L^2 ≤ c.span (rows u))
    {j : ℕˢ} (q : Pas.HP D.S (HCoord d j)) (hj : Sized D.n j a)
    (x : u.Γ) :
    dist (warp (t.act ((Frame.tor J q x).test p.gate)) (c.image m p.start))
      (c.image m (p.pos (D.arena.iso x))) ≤ torStep u := by
  obtain ⟨_,hsharp,hmatch⟩ := c.image_match hm _ hb p hb'
    (x := D.arena.iso x) (Frame.localized_tor J h q hd hj x)
  have hv := Frame.tor_valid J q hd hj x
  have ho := orbit_pos hb p (D.arena.iso x)

  have hg r := (hmatch r r le_rfl).gap_raw (rows_le u) (c.back_image hm ho _ _)
    hv.good hv.pure (hv.cost.trans hc) hsharp
  have hu := (hv.eligible (H := ⊤) (g := p.gate) (fun _ => trivial)).act t
  rw [show (Frame.tor J q x).twist _ _ = (Frame.tor J q x).test p.gate from rfl] at hg
  simp_rw [← cut_warp hu] at hg
  refine (dist_gaussian (show 0 < u.L by money only)
    ?_ (c.law_image hm ho) hg).trans ?_
  · simpa [c.law_image hm (p.start_orbit.mono hb)] using
      displ_warp (t.act ((Frame.tor J q x).test p.gate)) 0 (c.image m p.start)
  · simp only [sub_neg_eq_add]
    have he := tor_fracture hk' hC
    generalize fracture u k C (torRadius u C) = r at he ⊢
    money only [he]


variable (W : Workshop D s) {M : Type} (l : Layout u M)

def photo (m : Meter (F t.Cut)) (l : Layout u M) := c.image m (center D.arena l)

omit hm [FlagTheory] in
lemma orbit_center : Orbit (bins_dvd u) (center D.arena l) :=
  (center_orbit ..).mono (bins_dvd u)

lemma testF_photo (β : M → ℤ) (hβ : ∀ i, |β i| ≤ u.r) (x : u.Γ) :
    dist (warp (t.act (W.testF J l β x)) (c.photo m l))
      (m.act (l.shift (fun i => β i • x)) (c.photo m l)) ≤ torStep u := by
  rw [W.testF_eq, photo, c.act_image hm (orbit_center l),
    ← funext (layout_pos D.arena l (u.lvl_dvd none) β x)]
  refine c.dist_tor hm J (bins_dvd u) (by money) (layoutPattern D.arena l _ β)
    (C := u.X) (by money) ?_ (fek_fits u W.pos) ?_
    (W.station none) (u.j_sized D.large W.pos none) x
  · intro w
    show |(β (l.mark w) : ℝ)| ≤ u.r
    exact_mod_cast hβ _
  · simp only [jScale, span]
    money [W.pos]

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
