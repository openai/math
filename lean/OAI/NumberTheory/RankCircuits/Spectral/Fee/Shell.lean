/- Changed for OAI.NumberTheory.EllipticRank. -/
module
-- OAI.NumberTheory.EllipticRank changes: HX sig param.

public import OAI.NumberTheory.RankCircuits.Flags.Envelope
public import OAI.NumberTheory.RankCircuits.Flags.Refine
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Envelope

open NSA Growth HX
set_option synthInstance.maxSize 4096

variable {G h g : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.View g} {e : g ≤ h ∧ h ≤ G}
  (E : Envelope (V.refine e)) {X Y : (V.refine e).Pt}

private theorem fits (x : X.Fits g) : g.Mod (E.D X).val := by
  rtrop [E.D_bound X,(V.drop e).norm x]

private def chip (x : V.Pt) := g.res (E.D (V.drop_onto e x).choose).val

private theorem tracks_chip' (x : V.Pt) (p : X.Fits g)
    (dx : V.drop e X = x) : Tracks (E.D X) (E.chip x) := by
  unfold chip
  obtain ⟨q,dy⟩ := (V.drop_onto e x).choose_spec
  generalize (V.drop_onto e x).choose = Y at *
  have d := ((V.drop e).eq_iff p q).mp (dx.trans dy.symm)
  xrtrop only [E.abs_D_sub X Y,d,e.1,E.fits p,E.fits q]

private theorem tracks_chip (p : X.Fits g) :
    Tracks (E.D X) (E.chip (V.drop e X)) :=
  E.tracks_chip' _ p rfl

private theorem legal_chip : Legal E.chip := by
  legal_intro I x hx
  obtain ⟨F,l,r⟩ := Obj.projects_choose hx.asLegal
  let X (i) := (V.refine e).project (F i) ((r i).fits.up e.1)
  have t (i) : Tracks (E.D (X i)) (E.chip (x i)) :=
    E.tracks_chip' _ (V.fits_refine e ((V.refine e).projects_project ..) (r i).fits)
      ((V.drop_project e (r i).fits).trans (r i).eq)
  obtain ⟨a,p⟩ := (show Legal (fun i => E.D (X i)) by unfold X; legal).approxRes
  apply plot_iff_legal.mpr
  exact legal_of_approx a (by legal) fun i => by rtrop only [t i,p i,e.1]

private theorem penalty_chip (I : NSA.Obj.{3}) (x : I → V.Pt) (hx : Richly x) :
    Penalty (fun i => E.chip (x i)) := by
  by_cases w : C.Wealth
  · obtain ⟨F,r,m,rfl⟩ := Obj.rich_projects hx
    let y (i) := (V.refine e).project (F i) ((m i).up e.1)
    refine (E.D.penalty I y (by unfold y; rich)).coarsen e.1 (fun i => ?_)
    have t : Tracks (E.D (y i)) (E.chip (V.project (F i) (m i))) :=
      E.tracks_chip' _ (V.fits_refine e ((V.refine e).projects_project ..) (m i))
        (V.drop_project e (m i))
    trop only [t]
  · have px := Obj.petit_of_not hx w
    have l := E.legal_chip
    generalize E.chip = f at *
    rich

/-- The envelope cost projected to the coarser view. -/
def shell : Loss V where
  toFun := E.chip
  legal_to := E.legal_chip
  penalty := E.penalty_chip
  convex x y c p q := by
    obtain ⟨X,a,rfl⟩ := V.drop_onto e x
    obtain ⟨Y,b,rfl⟩ := V.drop_onto e y
    let C := h.res c.val
    have t : Tracks C c := by unfold C; rtrop [e.1]
    have p' : 0 ≤ C := by unfold C; rtrop only [e.1,p]
    have q' : C ≤ 1 := by unfold C; rtrop only [e.1,q]
    rw [← (V.drop e).seg a b t]
    xrtrop only [E.D.convex X Y p' q',E.tracks_chip a,E.tracks_chip b,t,
      E.tracks_chip (a.seg b C)]
  shift x c := by
    obtain ⟨X,a,rfl⟩ := V.drop_onto e x
    have t : Tracks (h.res c.val) c := by rtrop [e.1]
    rw [← (V.drop e).shift a t]
    have m := E.tracks_chip (a.shift t.mod)
    rw [E.D.shift] at m
    rtrop only [m,E.tracks_chip a]
  sort x y := by
    obtain ⟨X,a,rfl⟩ := V.drop_onto e x
    obtain ⟨Y,b,rfl⟩ := V.drop_onto e y
    rw [← (V.drop e).inf a b, ← (V.drop e).sup a b]
    rtrop only [E.D.sort X Y,E.tracks_chip a,E.tracks_chip b,E.tracks_chip (a.inf b),
      E.tracks_chip (a.sup b)]
  nonneg x := by
    obtain ⟨X,a,rfl⟩ := V.drop_onto e x
    rtrop only [E.tracks_chip a]
  zero := by
    have t := E.tracks_chip Pt.fits_zero
    rw [E.D.zero,(V.drop e).zero] at t
    rtrop only [t]

theorem tracks_shell (p : X.Fits g) :
    Tracks (E.D X) (E.shell (V.drop e X)) := E.tracks_chip p

theorem invariant_shell (u : V.carrier.Aut)
    (h : ∀ X, E.D ((V.refine e).act u X) = E.D X) (x) :
    E.shell (V.act u x) = E.shell x := by
  obtain ⟨X,a,rfl⟩ := V.drop_onto e x
  rw [← V.drop_act e a]
  have b : ((V.refine e).act u X).Fits g :=
    let ⟨_,m,q⟩ := a; ⟨_,m,(((V.refine e).act u).box ..).mpr q⟩
  have t := E.tracks_shell b
  rw [h] at t
  rtrop only [t,E.tracks_shell a]

end OAI.NumberTheory.RankCircuits.Arena.Envelope
