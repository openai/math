module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.Cabochon
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Cohort
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Enact
import OAI.NumberTheory.Langlands.LatticeModifications.InterpolateRetag

/-!
# Stencil poses yield finite day registers uniformly in plaques

Geometry (meridian stencil from Jasper) + residual packing → gem cut.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gild

open Set

open Wall FieldSetup Filigree

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  (g : Rise l Unit)
  (c : (g.shape g.base).Center)

section

  section Poses

  open MGL

  abbrev Spangles {I M : Type} (W) (pose : I → M → (Scene g).Strings) :=
    c.Spangles (Scene g) _ (beta g) W pose
  abbrev tube := c.tube (Scene g) _ (beta g)
  abbrev mint := c.mint (Scene g) _ (beta g)
  abbrev Tokens := c.a.Levels × c.a.Bases ℤ
  abbrev Radii := (g.y ()).Radii false c.a

  def plain (b : c.a.Bases (AinfC p)) (m : Tokens g c) : (Scene g).Strings :=
    mint g c m.1 (b * c.a.sendBases (Int.castRingHom _) m.2)

  /-- Radial pose register. The parameter h is an adelic representative.
  At any plaque we make one choice of h per foot; finite reduction is uniform
  even as those choices and plaques vary. -/
  def radial (r : Radii g c) (h : MGL S.n (Adele F)) : Tokens g c → (Scene g).Strings :=
    plain g c (r.base h p l)

  lemma packs_radial (r : Radii g c) : Packs g (radial g c r) := by
    obtain ⟨Y,hY,h⟩ := r.short p l
    refine ⟨_, hY.image (υ g), ?_⟩
    intro i m
    obtain ⟨y,hy,h⟩ := h i m.1 m.2
    exact ⟨_,⟨y,hy,rfl⟩,fun _ => h⟩

  lemma ball_plain (b m d) :
      (Scene g).ball (plain g c b m) d ⊆ tube g c d := by
    intro x hx
    exact ⟨_, c.mem_targets .., Wall.Scene.Near.symm hx⟩

  open Profile

  abbrev showplace {A : Type} [CommRing A] (s : c.Charts A) :=
    c.showplace (Scene g) _ (beta g) s

  section
  variable {A : Type} [CommRing A] (s : c.Charts A)
    (f : A →+* l.field.W)

  def jewel (b : c.Masks l.field.W) (z : s.I → ℤ) : (Scene g).Strings :=
    c.face (Scene g) _ (beta g) s f b (fun i => z i)

  lemma spangles_jewel_aux (j : JasperAPI) (hs : s.Proper) {I : Type}
      (b : I → c.Masks l.field.W)
      (W) (hw : ∀ i d, showplace g c s f (b i) d = W d)
      (hw' : ∀ d, W d ⊆ tube g c d) :
      Spangles g c W (fun i => jewel g c s f (b i)) := by
    refine ⟨fun {_} _ => hw' _, ?_, ?_⟩
    · intro i z d _ x hx
      rw [← hw i]
      exact ⟨_, Wall.Scene.Near.symm hx⟩
    · intro B ε he
      have hp : 2 < p.val := lt_trans (by decide) l.large
      obtain ⟨V,hV,H,hH,st⟩ :=
        j.meridian c _ _ (beta g) s hp (β_standard p) hs B he
      refine ⟨V,hV,H,hH,?_⟩
      intro D hD i κ hk u hu y hy hf d hd x
      rw [← hw i]
      exact st D hD f (b i) hk hu hy.2 hf d hd x

  variable (b : c.Masks l.field.W)

  lemma spangles_jewel (j : JasperAPI) (hs : s.Proper) :
      Spangles g c (showplace g c s f b)
        (fun _ : Unit => jewel g c s f b) :=
    spangles_jewel_aux g c s f j hs (fun _ => b) _ (fun _ _ => rfl)
      (c.showplace_sub _ _ _ s f b)

  lemma packs_jewel :
      Packs g (fun _ : Unit => jewel g c s f b) := by
    obtain ⟨V,hV,h⟩ := c.face_finite _ _ (beta g) s f (Digit.logP_pos p)
    refine Packs.of (jewel g c s f b) (fun _ _ => rfl) hV ?_
    intro x
    obtain ⟨y,hy,h⟩ := h x
    exact ⟨y,hy,h b⟩

  end

  section
  variable (s : c.Charts ℤ)

  def token (z : s.I → ℤ) : Tokens g c := (s.levels,(s.pose (RingHom.id _) z).1)

  variable [(g.shape g.base).NoAux]

  lemma plain_token (b : c.a.Bases l.field.W) (z : s.I → ℤ) :
      plain g c b (token g c s z) = jewel g c s (Int.castRingHom _) (b,1) z := by
    let f : ℤ →+* l.field.W := Int.castRingHom _
    let e := s.pose (RingHom.id _) z
    apply c.ext
    apply Tags.String.ext _ (funext fun i => (c.bare.false i).elim)
    rw [jewel, Shape.Center.face, c.enact_lat]
    have hb := s.map_pose (RingHom.id _) f z
    rw [RingHom.comp_id] at hb
    change Pose.map f e = s.pose f (fun i => z i) at hb
    rw [← hb]
    rfl

  end

  variable [(g.shape g.base).NoAux]

  lemma spangles_plain (j : JasperAPI) :
      Spangles g c (tube g c) (plain g c) := by
    obtain ⟨s,hfull,hproper⟩ := Profile.has_chart c.profile c.a
    let f : ℤ →+* l.field.W := Int.castRingHom _
    have z := spangles_jewel_aux g c s f j hproper (fun b => (b,1)) (tube g c)
      (fun b => c.showplace_full _ _ _ s f (b,1) hfull)
      (fun _ => subset_rfl)
    exact z.mono (token g c s) (plain_token g c s) fun b m {_} _ => ball_plain g c b m _

  lemma spangles_radial (r : Radii g c) (j : JasperAPI) :
      Spangles g c (tube g c) (radial g c r) :=
    (spangles_plain g c j).comp (fun h => r.base h p l)

  end Poses

  section Cutting

  variable (s : S.FanMap)

  open FieldSetup.Scope.Quake in
  lemma retags : Retags g := by
    intro x
    obtain ⟨a,rfl⟩ := Tags.Framed.string_surjective x
    obtain ⟨b,hb⟩ := lift_framed (a := g.y ()) (l := l) (Digit.logP_pos p) (β_synch g) a
    exact ⟨b.string, fun i => Coset.close_mk_of_congr (hb.lat i),
      fun i => Coset.close_mk_of_congr (hb.aux i)⟩

  variable {M : Type} (pose : Fin s.n → M → (Scene g).Strings)

  /-- Each pose comes with a foot index. -/
  def gem : Gem g (Fin s.n × M) where
    base := c
    foot m := s.foot l m.1
    pose m := σ g (pose m.1 m.2)

  variable {g c s pose}

  variable [HaveLocale]

  lemma cut {W Y} (h : c.Spangles (Scene g) _ (beta g) W pose)
      (hm : ∀ i m, Matches g Y (pose i m)) :
      (gem g c s pose).Cut (toll g s W) Y := by
    let := l.action
    refine ⟨fun _ e x => toll_mono e x, ?_, ?_, ?_⟩
    · rintro ⟨i,m⟩
      have hx := (Scene g).mem_ball (pose i m) 1
      obtain ⟨y,hy,hxy⟩ := hm i m
      have hr := lit_reads s (h.ball_paradigm zero_lt_one hx) hxy i
      exact ⟨y,hy,hr,_,Digit.logP_pos p,hxy⟩
    · rintro ⟨i,m⟩ D hd x hf hx
      exact (pay hd (h.ball i m hd hx) (mem_iUnion.mpr ⟨i,hf⟩)).ge
    · intro B ε _ he
      obtain ⟨V,hV,H,hH,st⟩ := h.prod finite_univ B ε he
      refine ⟨V,hV,H,hH,?_⟩
      intro D hD
      obtain ⟨N,hN⟩ := tier g s c
      refine ⟨N,?_⟩
      intro x r hr
      obtain ⟨w,hw,hf,d,hd,hwd⟩ := sweep hr.1.le hr.2
      have hdi : d ∈ Ioc (0:ℝ) D := ⟨hr.1.trans hd.1,hd.2⟩
      refine ⟨w,hw,h.paradigm hdi.1 hwd,?_,?_⟩
      · intro x' e hx'
        exact hN x' (e.symm ▸ hf) hx'
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hf
        intro κ y u hk hy hu earn
        exact st D hD i κ hk u hu y hy
          (fun m hm => earn (i,m) hm hi)
          d hdi _ hwd r hd.1.le

  end Cutting

  variable [HaveLocale]

  lemma marker (j : JasperAPI)
      {A : Type} [CommRing A] (s : c.Charts A)
      (f : A →+* l.field.W) (b : c.Masks l.field.W) (hs : s.Proper) :
      ∃ Y : Set (Root g), Y.Finite ∧ ∀ m t,
        (jewelGem g c s f b t).Cut ((markedLounge g c m s f b).toll t) Y := by
    obtain ⟨Y,hy,h⟩ := (packs_jewel g c s f b).matches_all (retags g)
    have ok := spangles_jewel g c s f b j hs
    refine ⟨Y,hy,fun m t => ?_⟩
    exact cut (s := t) (ok.comp (fun _ => ())) (fun _ => h ())

end

variable [HaveLocale]

public lemma elev (j : JasperAPI) : Fare g := by
  refine ⟨?_,?_,fun c => marker g c j⟩
  · intro c
    obtain ⟨s,hfull,hproper⟩ := Profile.has_chart c.profile c.a
    let f := Int.castRingHom l.field.W
    obtain ⟨Y,hy,h⟩ := marker g c j s f 1 hproper
    refine ⟨Y,hy,fun m => ?_⟩
    have hL : markedLounge g c m s f 1 = plainLounge g c m :=
      congrArg (Lounge.mk m) (funext (c.showplace_full _ _ (stageBeta g) s f 1 hfull))
    rw [← hL]
    exact jewel_admits (h m)
  · intro c _ r
    obtain ⟨Y,hy,h⟩ := (packs_radial g c r).matches_all (retags g)
    have ok := spangles_radial g c r j
    refine ⟨Y,hy, ?_⟩
    intro m t b
    refine ⟨gem g c t (fun i => radial g c r (b i)), ?_,fun _ => rfl,fun _ => rfl⟩
    exact cut (s := t) (ok.comp b) (fun i => h (b i))

end OAI.NumberTheory.Langlands.LatticeModifications.Gild
