module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Boulevard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Dune
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Grande
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPole

/-!
Zariski lift through full lease and uniqueness of actor.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

lemma pass_zar {t : ℕ∞} {Y : Space R.k} {f : Y ⟶ S.poles} (s : S.Safe t m f) :
    ZarSurj (S.pass t m f) := by
  intro A y
  let d : S.port t m f A :=
    ⟨(((fun i => ((uBranch.taut t m (S.mast f i)).app y).val.1),(f.app y).2), y), rfl⟩
  apply (S.seat_routes m ((S.shore t m f).app d)).mono
  rintro B φ ⟨⟨⟨a,b⟩,e⟩,h⟩
  have e₀ : (S.traffic m).src.app a = (S.shore t m f).app ((S.port t m f).map φ d) :=
    h.trans ((S.shore t m f).naturality _ _).symm
  exact ⟨⟨((S.portSail s).act _ _ e₀,b), ((S.portSail s).app_act ..).trans e⟩,rfl⟩

variable [S.Tidy] [S.Boulevard]

lemma bridge_full_zar : ZarSurj (S.bridge S.fits_max) := by
  let f := S.bridge (S.fits_top (m:=((1 : ℕ) : ℕ∞)) (by simp))
  let p := S.lowerTrim (show (((1 : ℕ) : ℕ∞)) ≤ ⊤ from le_top)
  let P := pb f p
  let q : P.onCore R.p ⟶ S.trim ⊤ := P.coreProj R.p ≫ pb.snd ..
  have hf : ZarSurj f := S.bridge_zar _
  have hq : ZarSurj q := (PerfectLocal.zarEquiv.surj).comp (by
    intro A y
    apply (hf (p.app y)).mono
    rintro B φ ⟨x,e⟩
    exact ⟨⟨(x,_),e.trans (p.naturality φ y).symm⟩,rfl⟩)
  intro A y
  apply (hq y).mono
  rintro B φ ⟨⟨⟨x,z⟩,e⟩,ez⟩
  have xz := (S.bridge_track (S.fits_top (m:=((1 : ℕ) : ℕ∞)) (by simp)) x).symm.trans e
  obtain ⟨u,hu⟩ := exists_finish (S:=S) S.fits_max.pos _ z
    ((S.visage_track _).trans ((S.visage_track _).symm.trans
      (congrArg ((S.visage ((1 : ℕ) : ℕ∞)).app) xz)))
  exact ⟨jet ⊤ _,(bridge_jet ..).trans
    ((congrArg ((S.trim ⊤).map (core.proj R.p B)) hu).trans ez)⟩

lemma target_full_zar (a : ℕ) : ZarSurj (S.target ⊤ S.fits_max (S.coreIncl a)) := by
  rw [← board_pass]
  refine ZarSurj.comp ?_ (S.pass_zar ⟨a,.top,S.withinCores_incl a⟩)
  intro A d
  apply (S.bridge_full_zar d.val.2).mono
  rintro B φ ⟨x,e⟩
  let y := (S.ship ..).map φ d
  exact ⟨⟨(y.val.1,x), y.property.trans (congrArg ((S.seat _).app) e.symm)⟩,
    Subtype.ext (Prod.ext rfl e)⟩

omit [S.Boulevard] in
lemma arrow_joint (h : S.Fits m l) (u v : (S.gd l).arr A)
    (s : (S.gd l).src.app u = (S.gd l).src.app v)
    (r : (S.gd l).tgt.app u = (S.gd l).tgt.app v)
    (c : (S.bell m).app ((S.runMap h).arr.app u) =
      (S.bell m).app ((S.runMap h).arr.app v)) :
    (S.forgetMap h.le).arr.app u = (S.forgetMap h.le).arr.app v := by
  rw [← widen_key h, comp_app, comp_app]
  apply congrArg
  exact GD.Restrict.Arrow.ext s r (S.street_ext (congrArg ((S.bridge h).app) s) c)

omit [S.Boulevard] in
lemma badge_free [PerfectRing A R.p] (b : Badge S A) {x y : S.Actor ⊤ A}
    {hx hy} (e : b.act x hx = b.act y hy) : x = y := by
  let u := b.arrow x hx ⊤
  let v := b.arrow y hy ⊤
  have t := congrArg (fun z => z.low ⊤) e
  simp only [Badge.low_act] at t
  have a := S.arrow_joint S.fits_max u v rfl t (by
    funext i
    have ci : Actor.close i x = Actor.close i y :=
      inv_injective (mul_left_cancel (a:=b.g i) (congrArg (fun z => z.g i) e))
    refine (bell_of_actor S.fits_max u x hx rfl i).trans ?_
    rw [ci]
    exact (bell_of_actor S.fits_max v y hy rfl i).symm)
  unfold u v at a
  rw [Badge.forget_arrow,Badge.forget_arrow] at a
  exact (Actor.lower_refl x).symm.trans ((congrArg (fun z => z.actor) a).trans (Actor.lower_refl y))

lemma duneLaw : S.DuneLaw where
  lift := S.target_full_zar
  relate b c e := by
    obtain ⟨x,hx,rfl⟩ := b.pole_eq_iff c |>.1 e
    exact ⟨x,⟨hx,rfl⟩,fun _ ⟨_,r⟩ => S.badge_free b r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
