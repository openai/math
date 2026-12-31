module

public import OAI.NumberTheory.Langlands.ScreenPP
public import OAI.NumberTheory.Langlands.RankPP.Edge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.OnAir
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Inset
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-!
# Bounded-term edge completion; ceiling copies

We want to realize the interval under a horizontal
cut as a new station. Here: from a suitable film respecting relative
term ranks in the interval, get such a station by casting. In
`Sidelight`: build the film.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections.Packet

variable {V : Mat → Type}

/-- Evaluation in an interval specified by would-be tops. -/
def belowTerm {T : RawPP Mat} (e : ∀ k, T.pred k)
    (g : ∀ {k}, V k → T.pred k) {k} : PPTerm V k → T.pred k
  | .var x => g x
  | .top => e k
  | .bot => ⊥
  | .sup s t => belowTerm e g s ⊔ belowTerm e g t
  | .inf s t => belowTerm e g s ⊓ belowTerm e g t
  | .map f t => T.map f (belowTerm e g t)
  | .pre f t => T.pre f (belowTerm e g t) ⊓ e k

theorem below_rename {S T : RawPP Mat} {U : Mat → Type}
    (j : S.Hom T)
    {e : ∀ k, S.pred k} {f : ∀ k, T.pred k}
    (ht : ∀ k, j (e k) = f k)
    (g : ∀ {k}, V k → S.pred k)
    (h : ∀ {k}, U k → T.pred k)
    (ρ : ∀ {k}, V k → U k)
    (hv : ∀ {k} (x : V k), j (g x) = h (ρ x))
    {k} (a : PPTerm V k) :
    j (belowTerm e g a) = belowTerm f h (a.rename ρ) := by
  induction a <;> simp_all only [belowTerm, PPTerm.rename, PPTerm.bind,
    j.app_bot, j.app_sup, j.app_inf, j.app_map, j.app_pre]

variable {S T : RankPP Mat}
variable {e : ∀ k, T.pred k}
variable {f : ∀ {k}, V k → S.pred k} {g : ∀ {k}, V k → T.pred k}

/-- The relative term values in T correspond in rank (up to a positive
factor) to ordinary term values in S; thus we have an Edge from S
to T. Dense extension argument as in `RawPP.Hom.DenseExtension`. -/
theorem Loads.edge (l : Loads S f) [T.Complete] {r : ℝ} (hr : 0 < r)
    (h : ∀ {k} (a : PPTerm V k), rk (belowTerm e g a) = r * rk (a.eval f)) :
    ∃ j : S.Edge T, (∀ k, j ⊤ = e k) ∧ (∀ {k} (x : V k), j (f x) = g x) := by
  have scale {k} (a b : PPTerm V k) :
      dist (belowTerm e g a) (belowTerm e g b) = r * dist (a.eval f) (b.eval f) := by
    rw [T.dist_eq, S.dist_eq]
    unfold RawPP.Length.dist
    rw [mul_sub]
    exact congrArg₂ (· - ·) (h (a.sup b)) (h (a.inf b))
  have step k : ∃ j : S.pred k → T.pred k, Continuous j ∧
      ∀ a, j (a.eval f) = belowTerm e g a := by
    let eval := fun a : PPTerm V k => a.eval f
    let := PseudoMetricSpace.induced eval inferInstance
    have hf : Isometry eval := Isometry.of_dist_eq fun _ _ => rfl
    have hg : LipschitzWith ⟨r, hr.le⟩ (belowTerm e g (k := k)) :=
      .of_dist_le_mul fun p q => (scale p q).le
    have ui := hf.isUniformInducing
    have ug := hg.uniformContinuous
    exact ⟨_, (uniformContinuous_uniformly_extend ui (l k) ug).continuous,
      uniformly_extend_of_ind ui (l k) ug⟩
  choose j cj eq using step
  have top (k) : j k ⊤ = e k := eq k .top
  let := fun k => RankMetric.topologicalLattice (S.pred k)
  let := fun k => RankMetric.topologicalLattice (T.pred k)
  refine ⟨⟨@j, r, hr, fun {_} => eq _ .bot, ?_, ?_, ?_, ?_, ?_⟩, top,
    fun x => eq _ (.var x)⟩
  · intro k
    refine (l k).induction_on₂ ?_ (fun a b => ?_)
    · exact isClosed_eq ((cj k).comp continuous_sup)
        (((cj k).comp continuous_fst).sup ((cj k).comp continuous_snd))
    · rw [eq, eq]
      exact eq _ (a.sup b)
  · intro k
    refine (l k).induction_on₂ ?_ (fun a b => ?_)
    · exact isClosed_eq ((cj k).comp continuous_inf)
        (((cj k).comp continuous_fst).inf ((cj k).comp continuous_snd))
    · rw [eq, eq]
      exact eq _ (a.inf b)
  · intro X Y u
    refine l.closed ?_ (fun a => ?_)
    · exact isClosed_eq ((cj Y).comp (S.continuous_map u))
        ((T.continuous_map u).comp (cj X))
    · rw [eq]; exact eq _ (.map u a)
  · intro X Y u
    refine l.closed ?_ (fun a => ?_)
    · exact isClosed_eq ((cj X).comp (S.continuous_pre u))
        (((T.continuous_pre u).comp (cj Y)).inf continuous_const)
    · rw [top, eq]; exact eq _ (.pre u a)
  · intro k
    refine l.closed ?_ (fun a => ?_)
    · exact isClosed_eq (continuous_rk.comp (cj k)) (continuous_const.mul continuous_rk)
    · rw [eq, h]
end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Ceiling films produce insets
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections.Packet

variable {t : Terrain} {D : Desk t}

/-- Ceiling cuts (ultimately array powers of a unary horizontal cut). -/
structure Ceiling (D : Desk t) where
  h (k) : D.H.pred k

namespace Ceiling
variable (c : Ceiling D)

def s (k) := D.hs (c.h k)
def f (k) := D.sf (c.s k)
def w (p) (k) := D.read p 0 (c.s k)

def roll : Roster where
  V k := Set.Iic (c.f k)
  S k := Set.Iic (c.s k)
  H k := Set.Iic (c.h k)
  sv x := ⟨D.sf x.val, D.sf.mono x.property⟩
  hs x := ⟨D.hs x.val, D.hs.mono x.property⟩

def clipS {k} (x : D.S.pred k) : c.roll.S k :=
  ⟨x ⊓ c.s k, inf_le_right⟩

def clipF {k} (x : D.F.pred k) : c.roll.V k :=
  ⟨x ⊓ c.f k, inf_le_right⟩

def pitched (p) {k} (x : c.roll.Local k) : (D.wheel p).pred k :=
  D.read p x.1 x.2.val

variable {L : ℝ} {F : Fixture L} {v v' : Venue F}
variable {l : League F t}

/-- Clipped paints carrying term ranks and switches. -/
structure Copy (x : Film v c.roll t) : Prop where
  hot : x.Hot
  gen {k} (a : PPTerm c.roll.V k) (X u) :
    rk (x.g.gen X u a) = rk (belowTerm c.f (·.val) a) * X.val.mass
  joint (p) {k} (a : PPTerm c.roll.Local k) (X u) {g h} (le : g ≤ h) :
    (v.B.P.place p.val).len (x.g.joint X u p g h a).obj =
      rk (belowTerm (c.w p) (c.pitched p) a) * ((h-g)*X.val.mass)
  clip {p i u y z} (h : D.Switch p i u y z)
      (e : c.s _ ⊓ u ⊔ c.s _ ⊓ y = c.s _) :
    x.g.Split .full p i (c.clipS u) (c.clipS y) (c.clipF z)

private theorem scale {r x y : ℝ}
    (h : ∀ m, (m*r)*y ≤ m*x) : x = r*y := by
  linarith [h 1, h (-1)]

variable {c} {x : Film v c.roll t}
  (cp : c.Copy x) (hL : t.L ≤ L)
  (k : Cast l v' c.roll) (sub : x.Record ⊆ k.film.Record)
include cp hL sub

-- Transfer affine bounds from a Copy to the resulting cast. See also
-- `OnAir` (Broadcast.gen_match etc. for a non-relative variant).
theorem edge_w (p) :
    ∃ j : (k.K.wheel p).Edge (D.wheel p),
      (∀ a, j ⊤ = c.w p a) ∧ ∀ {a} (y : c.roll.Local a), j (k.d.pitched p y) = c.pitched p y :=
  (k.fills.wheel p).edge x.pos fun e => scale fun m => by
    apply (k.b.checkJoint k.d hL _ _ _ _).mp
    apply sub
    intro X _ a b h
    rw [Fin.sum_univ_one, cp.joint p e X _ h.le]; exact le_of_eq (by ring)

theorem rank_f {a} (e : PPTerm c.roll.V a) :
    rk (belowTerm c.f (·.val) e) = x.mass * rk (e.eval k.d.v) := by
  refine scale fun m => ?_
  apply (k.b.checkGen k.d hL e _ _).mp
  apply sub
  intro X _
  rw [Fin.sum_univ_one, cp.gen]; exact le_of_eq (by ring)

theorem rank_s {a} (e : PPTerm c.roll.S a) :
    rk (belowTerm c.s (·.val) e) = x.mass * rk (e.eval k.d.s) := by
  rw [← D.sf.rk_app, below_rename D.sf.toHom (f := c.f) (fun _ => rfl) _
    (·.val) c.roll.sv (fun _ => rfl) e, rank_f cp hL k sub]
  conv => rhs; rw [← k.K.sf.rk_app, k.K.sf.toHom.app_eval_term]
  simp_rw [PPTerm.eval_rename, k.d.sv]

theorem rank_h {a} (e : PPTerm c.roll.H a) :
    rk (belowTerm c.h (·.val) e) = x.mass * rk (e.eval k.d.h) := by
  rw [← D.hs.rk_app, below_rename D.hs.toHom (f := c.s) (fun _ => rfl) _
    (·.val) c.roll.hs (fun _ => rfl) e, rank_s cp hL k sub]
  conv => rhs; rw [← k.K.hs.rk_app, k.K.hs.toHom.app_eval_term]
  simp_rw [PPTerm.eval_rename, k.d.hs]

omit cp hL sub in
private theorem full_cut {S T : RankPP Mat} (j : S.Edge T)
    (ce : ∀ a, T.pred a) (ht : ∀ a, j ⊤ = ce a)
    (d : ∀ {a}, Set.Iic (ce a) → S.pred a)
    (hv : ∀ {a} (y : Set.Iic (ce a)), j (d y) = y) :
    j.Full ∧ ∀ a, Function.Surjective (d (a := a)) := by
  constructor
  · intro a z hz
    rw [ht] at hz
    exact ⟨_, hv ⟨z, hz⟩⟩
  · intro a z
    have hz := j.le_top z
    rw [ht] at hz
    exact ⟨⟨j z, hz⟩, j.injective (hv _)⟩

omit cp hL sub in
private theorem compl {S T : RankPP Mat} (j : S.Edge T) (hj : j.Full)
    {a} {u y : T.pred a} (h : IsCompl u y)
    (hs : j ⊤ ⊓ u ⊔ j ⊤ ⊓ y = j ⊤) :
    IsCompl (j.down u) (j.down y) := by
  constructor
  · rw [disjoint_iff, ← hj.down_inf, h.inf_eq_bot, ← j.app_bot, j.down_app]
  · rw [codisjoint_iff]
    apply j.injective
    rw [j.app_sup, hj.app_down, hj.app_down, inf_comm u, inf_comm y, hs]

theorem inset : ∃ r : k.K.Inset D, r.top = c.h _ := by
  obtain ⟨f, tf, ef⟩ := k.fills.v.edge x.pos (rank_f cp hL k sub)
  obtain ⟨fullf, _⟩ := full_cut f _ tf k.d.v ef
  obtain ⟨s, ts, es⟩ := k.fills.s.edge x.pos (rank_s cp hL k sub)
  obtain ⟨fulls, alls⟩ := full_cut s _ ts k.d.s es
  obtain ⟨h, th, eh⟩ := k.fills.h.edge x.pos (rank_h cp hL k sub)
  obtain ⟨fullh, allh⟩ := full_cut h _ th k.d.h eh
  choose w _ ew using edge_w cp hL k sub
  refine ⟨⟨h, s, f, w, fullh, fulls, fullf, ?_, ?_, ?_, ?_⟩, th _⟩
  · intro a z
    obtain ⟨y, rfl⟩ := allh a z
    erw [← k.d.hs y, es, eh]; rfl
  · intro a z
    obtain ⟨y, rfl⟩ := alls a z
    erw [← k.d.sv y, ef, es]; rfl
  · intro p i a z
    obtain ⟨y, rfl⟩ := alls a z
    erw [es]
    exact ew p (i, y)
  · intro p i u y z h hs
    apply k.firm.reflect (compl _ fulls (D.switch_compl h) hs)
    rw [ts] at hs
    have ht : .split p i (c.clipS u) (c.clipS y) (c.clipF z) ∈ k.film.Record := by
      apply sub
      intro
      exact cp.clip h hs
    have ds (u : D.S.Single) : s.down u = k.d.s (c.clipS u) := by
      apply s.injective; rw [fulls.app_down, ts, es]; rfl
    have df : f.down z = k.d.v (c.clipF z) := by
      apply f.injective; rw [fullf.app_down, tf, ef]; rfl
    rw [ds, ds, df]
    exact @ht

omit hL sub in
theorem Copy.inset (h : l.OnAir) (hv : l.Member v) :
    ∃ (E : l.campus.Kiosk) (r : E.Inset D), r.top = c.h _ := by
  obtain ⟨_, k, sub⟩ := h.cast x cp.hot hv
  exact ⟨_, Ceiling.inset cp h.le k sub⟩

end Ceiling
end OAI.NumberTheory.Langlands.GaloisReciprocity
