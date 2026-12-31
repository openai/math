module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.OnAir
public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Calm
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ride
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
import OAI.NumberTheory.Langlands.GaloisReciprocity.Conduct
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Registering a campus: from a seeded arithmetic to OnAir
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet

variable {L : ℝ} {f : Fixture L} {v w : Venue f}
variable {t : Terrain} {σ : Roster} {s : League f t} {D : Desk t}

namespace League

section
variable [FitKit] [ETape.DepthAPI] [ETape.RankAPI] [AgeAPI]

lemma onAir (s : League f t) (wide : 2 * t.L ≤ L) : s.OnAir := by
  refine ⟨wide,?_⟩
  intro v hv
  obtain ⟨w,m,p⟩ := s.relight (AgeAPI.sparks f t) hv
  refine ⟨w,m,?_⟩
  intro σ x hx
  obtain ⟨y,hy,u,unit,r⟩ := p x hx
  obtain ⟨D,z,d,fr,hz,e⟩ := (AgeAPI.calm hy r.still).conduct y.valid
    (FitKit.array _ _ y.valid) (by linarith [t.L_pos])
  let b : Broadcast w D := ⟨y.T,z,y.valid,unit,hz.toLaws⟩
  obtain ⟨c,ec⟩ := Cast.of_firm m b d hz fr
  have eq : c.film = y := by
    rw [ec]
    change Film.mk y.T (z.bySpell d) y.valid = y
    rw [e]
  exact ⟨c,eq.symm ▸ u,eq.symm ▸ r⟩

end

private lemma reindex {I : Type} (s : Finset I) :
    ∃ n, ∃ j : Fin n → I, ∀ f : I → ℝ, ∑ i ∈ s, f i = ∑ k, f (j k) := by
  let e := (Fintype.equivFin (↑s)).symm
  refine ⟨_,fun i => e i,fun f => ?_⟩
  rw [e.sum_comp (fun i : s => f i.val)]
  exact (s.sum_attach f).symm

lemma records (hL : t.L ≤ L) (x : Film v σ t)
    (b : Broadcast w D) (d : Spell σ D) (hb : b.firm)
    (sub : x.Record ⊆ (b.film d).Record) : d.Records x.g .full where
  generic s f _ e c hx := by
    obtain ⟨n,j,h⟩ := reindex s
    rw [h,← b.gen_iff d hL (fun i => f (j i)) (fun i => e (j i))]
    apply sub
    intro X hX
    have t := hx X hX
    rwa [h] at t
  pitched p _ s f _ e c hx := by
    obtain ⟨n,j,h⟩ := reindex s
    rw [h,← b.joint_iff d hL p (fun i => f (j i)) (fun i => e (j i))]
    apply sub
    intro X hX a b' le
    have t := hx X hX a b' le
    rwa [h] at t
  split p i u v z hx hc := Recital.Strict.reflect hb hc (@sub (.split p i u v z) hx)

lemma OnAir.host [FitKit] (h : s.OnAir) (hv : v.ledger t ≤ s.peak.ledger t) :
    s.campus.Host v.B L := by
  intro T hT σ g z hg
  let G := FitKit.array _ _ hT
  let x : Film v σ t := ⟨T,g.expand G,hT⟩
  obtain ⟨_,c,q⟩ := h.entry x (hg.expand G hT.mult_pos) hv
  exact ⟨c.K,c.d,hg.records G hT.mult_pos (records h.le x c.b c.d c.firm q)⟩

lemma regular (s : League f t) [ETape.DepthAPI] [ETape.RankAPI] [VenueAPI]
    (rich : ∀ K : s.campus.Kiosk, K.Rich) :
    s.campus.Regular where
  rich := rich
  relax K := by
    obtain ⟨v,_,b,_,e⟩ := Broadcast.exists_firm K
    rw [e]
    intro ε c δ d x y h hd hc
    exact Glyph.relax_of_dist b.valid.mult_pos.le
      (b.laws.rhythm b.valid.places).dist_glyph h hd hc
  apx_bot K := by
    obtain ⟨v,_,b,_,e⟩ := Broadcast.exists_firm K
    have eq : b.showAt.glyph (⊥ : K.F.Single) = fun _ _ => ⊥ := by
      funext X w; exact (b.showAt.generic X w).app_bot
    rw [e,Broadcast.apx,eq]
    exact Glyph.Pays.bot
  apx_inf K := by
    obtain ⟨v,_,b,_,e⟩ := Broadcast.exists_firm K
    rw [e]
    intro ε c δ d x y h h'
    have eq : b.showAt.glyph (x ⊓ y) = fun X w =>
        b.showAt.glyph x X w ⊓ b.showAt.glyph y X w := by
      funext X w; exact (b.showAt.generic X w).app_inf x y
    rw [Broadcast.apx,eq]
    exact Glyph.Pays.inf h h' b.valid.fit
  apx_sup K := by
    obtain ⟨v,_,b,_,e⟩ := Broadcast.exists_firm K
    rw [e]
    intro ε c δ d x y h h'
    have eq : b.showAt.glyph (x ⊔ y) = fun X w =>
        b.showAt.glyph x X w ⊔ b.showAt.glyph y X w := by
      funext X w; exact (b.showAt.generic X w).app_sup x y
    rw [Broadcast.apx,eq]
    exact Glyph.Pays.sup h h' b.valid.fit
  cheap K x := by
    obtain ⟨v,_,b,_,e⟩ := Broadcast.exists_firm K
    rw [e]
    exact fun {ε} => b.laws.warm.cheap x ε
  horiz := by
    obtain ⟨c,h⟩ := VenueAPI.price f
    refine ⟨Glyph.htariff c t.L, ?_⟩
    intro K x
    obtain ⟨v,_,b,_,e⟩ := Broadcast.exists_firm K
    rw [e,Broadcast.apx]
    apply Glyph.exact_pay
    intro X hx
    rw [← congrArg (Glyph.htariff c) hx]
    exact (b.laws.warm.backed x).tariff b.valid.fit (h v b.T b.valid)
      (b.laws.warm.pure _).stable X

lemma register [RideAPI] [FitKit] [ETape.DepthAPI] [ETape.RankAPI] [AgeAPI]
    (studio : ∀ f : Fixture L, Studio f t)
    (B : Base) [B.Valid] (wide : 2 * t.L ≤ L) (seed : ∃ T : ETape B.P L, T.Valid) :
    ∃ (f : Fixture L) (s : League f t), s.OnAir ∧ s.campus.Host B L := by
  obtain ⟨T,h⟩ := seed
  obtain ⟨r,_,one⟩ := RideAPI.amplify B T h zero_lt_one
  obtain ⟨f,v,e⟩ := Venue.seed B _ r.valid one
  subst B
  obtain ⟨s,hs⟩ := (studio f).league v
  exact ⟨f,s,s.onAir wide,(s.onAir wide).host hs⟩

end League

end OAI.NumberTheory.Langlands.GaloisReciprocity
