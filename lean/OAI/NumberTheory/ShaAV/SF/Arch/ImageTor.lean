module

public import OAI.NumberTheory.ShaAV.SF.Arch.ImageMatch
public import OAI.NumberTheory.ShaFiniteness.Arch.Pass

/- Modified from ShaFiniteness.Arch.ImageTor; see also credits in ShaFiniteness. -/

/-!
# Torsion transmission of image flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)

@[money_unfold] def torStepV (u : ParamV) := 1 / u.L^2

namespace Canvas

omit [FlagTheory] in
lemma tor_fractureV {k : ℕ} {C : ℝ} (hk' : seedGridV u ≤ k) (hC : 0 < C) :
    fractureV u k C (torRadiusV u C) ≤ torFluxV u := by money

include hm

lemma dist_torV {d k : ℕ} [NeZero d] [NeZero k] {hd : d ∣ u.D} {hk : k ∣ u.D}
    (hb : u.R ∣ k) (hk' : seedGridV u ≤ k) (p : PatternV u.dim hd hk)
    {C a : ℝ} (hC : 0 < C) (hb' : ∀ w, |(p.b w : ℝ)| ≤ C)
    (h : LocFitsV u (widthV u s) d a (torRadiusV u C))
    (hc : 2 * a * u.L^1000 ≤ c.span (rowsV u))
    {j : ℕˢ} (q : Pas.HP D.S (HCoordV u d j)) (hj : Sized D.n j a)
    (x : u.Γ) :
    dist (warp (t.act ((FrameV.tor J q x).test p.gate)) (c.imageV m p.start))
      (c.imageV m (p.pos (D.arena.iso x))) ≤ torStepV u := by
  obtain ⟨_,hsharp,hmatch⟩ := c.image_matchV hm _ hb p hb'
    (x := D.arena.iso x) (FrameV.localized_tor J h q hd hj x)
  have hv := FrameV.tor_valid J q hd h.1 hj x
  have ho := orbit_posV hb p (D.arena.iso x)

  have hg r := (hmatch r r le_rfl).gap_raw (rows_leV u) (c.back_imageV hm ho _ _)
    hv.good hv.pure (hv.cost.trans hc) hsharp
  have hu := (hv.eligible (H := ⊤) (g := p.gate) (fun _ => trivial)).act t
  rw [show (FrameV.tor J q x).twist _ _ = (FrameV.tor J q x).test p.gate from rfl] at hg
  simp_rw [← cut_warp hu] at hg
  refine (dist_gaussian (show 0 < u.L by money only)
    ?_ (c.law_imageV hm ho) hg).trans ?_
  · simpa [c.law_imageV hm (p.start_orbit.mono hb)] using
      displ_warp (t.act ((FrameV.tor J q x).test p.gate)) 0 (c.imageV m p.start)
  · simp only [sub_neg_eq_add]
    have he := tor_fractureV hk' hC
    generalize fractureV u k C (torRadiusV u C) = r at he ⊢
    money (budget := 500000) only [he]

variable (W : WorkshopV D s) {M : Type} (l : LayoutV u M)

def photoV (m : Meter (F t.Cut)) (l : LayoutV u M) := c.imageV m (centerV D.arena l)

omit hm [FlagTheory] in
lemma orbit_centerV : OrbitV (bins_dvdV u) (centerV D.arena l) :=
  (center_orbitV ..).mono (bins_dvdV u)

lemma testF_photoV (β : M → ℤ) (hβ : ∀ i, |β i| ≤ u.r) (x : u.Γ) :
    dist (warp (t.act (W.testF J l β x)) (c.photoV m l))
      (m.act (l.shift (fun i => β i • x)) (c.photoV m l)) ≤ torStepV u := by
  rw [W.testF_eq, photoV, c.act_imageV hm (orbit_centerV l),
    ← funext (layout_posV D.arena l (u.lvl_dvd none) β x)]
  refine c.dist_torV hm J (bins_dvdV u) (by money) (layoutPatternV D.arena l _ β)
    (C := u.X) (by money) ?_ (fek_fitsV u W.pos) ?_
    (W.station none) (u.j_sized D.large W.pos none) x
  · intro w
    show |(β (l.mark w) : ℝ)| ≤ u.r
    exact_mod_cast hβ _
  · simp only [span]
    money [W.pos]

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
