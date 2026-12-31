module

public import OAI.NumberTheory.Langlands.Low.Dock.Burst
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpLever
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.Length.WinLength
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Exact slots in any dock burst

Empty-support exactness plus lever liberation gives exactness for *any*
tiny support. Thus support by invariance means display on literal slots.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace WireSys.Amplifier

variable {N C D : Ac.{0}} [Tensor N] [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF N C} {G : AF N D} {p : Porthole F} {q : Porthole G}
    {S : Store} {B : ChartBook S} {K : PackOn B N}
    {A : p.sys.Amplifier K q.sys} {T : q.ten.Controller S}
    (d : A.Dances (.id S) T.storage) (a : A.Full)
    (free : ∀ {X} (x : Sb (G X)), T.Supports ⊥ x → ∃ u, A.base u = x)
    {X : N}

include d a free

theorem exact_support (i) (x : Sb (G X)) :
    T.Supports (B.loc i) x ↔ ∃ y, A.close i y = x := by
  constructor
  case mpr =>
    rintro ⟨y, rfl⟩
    exact d.support i y
  intro h
  -- Install battery as explicit wire, release x into it.
  let Y := K.bat i
  let z := (q.active.wl X (A.lever i)).push (q.sys.ten.cyl Y x)
  have hi : T.Supports (B.loc i) z := by
    intro m n e
    change (T.run m).wireSb _ = (T.run n).wireSb _
    unfold z
    rw [RawPP.Hom.wireSb_push, RawPP.Hom.wireSb_push]
    exact congrArg₂ Mor.push
      ((lever_handle a T d i).supports.wl X e) (T.supports_cylSb h Y e)
  have hf : T.Supports ⊥ z := by
    -- Released relation also lives off region i.
    obtain ⟨k, le, y, rfl⟩ := ((B.eventually_le i).and (a.eventually_close x)).exists
    obtain ⟨j, hj⟩ := B.exists_prefix le
    obtain ⟨r, hr⟩ := A.lever_push hj.symm y
    have hu : T.Supports (B.loc j) z := by rw [show z = _ from hr]; exact d.support j r
    simpa [hj.disjoint.eq_bot] using hu.inf hi
  obtain ⟨r, hr⟩ := free _ hf
  let b := (tBraid X Y).hom
  refine ⟨p.sys.map b r, ?_⟩
  have hz : (q.active.wl X (A.lever i)).push (A.base r) = q.sys.ten.cyl Y x := by
    rw [hr]
    unfold z
    rw [← Mor.seq_push, ← Active.wl_seq, lever_sq, Active.wl_aid, Mor.aid_push]
  have hc : q.sys.ten.lcyl Y (A.close i (p.sys.map b r)) = q.sys.ten.lcyl Y x := by
    rw [← lever_close, A.base.app_map]
    change (q.active.wr ..).push ((G.map b).push (A.base r)) = _
    rw [← Mor.seq_push, ← Active.wl_braid, Mor.seq_push, hz]
    rfl
  have k := q.sys.dist_lcyl Y (A.close i (p.sys.map b r)) x
  rw [hc, dist_self, ← A.base.mass_eq, A.small i, one_mul] at k
  exact dist_eq_zero.mp k.symm


omit d a free in
private theorem lift_aux {Y : N} (E : p.Emb q) (g : Mor (G X) (G Y))
    (hw : ∃ r, E.sb r = G.graphSb g) :
    ∃ f, E.map f = g := by
  obtain ⟨r, h⟩ := hw
  change E.hom.wireSb r = _ at h
  have hi : Function.Injective (E.hom.wireSb (X := bip X Y)) := E.injective
  obtain ⟨f, rfl⟩ := F.of_complement r
    (hi (by rw [E.hom.wireSb_inf, h, E.hom.wireSb_prod]; simp [G.graphSb_inf]))
    (hi (by rw [E.hom.wireSb_sup, h, E.hom.wireSb_prod]; simp [G.graphSb_sup]))
  exact ⟨f, G.graphSb_inj.mp ((E.graph _).symm.trans h)⟩

end WireSys.Amplifier

namespace Low.Dock.Burst

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  [Wires.ExtensionKit.{0, 0}]
variable {B : Cloud} [B.Central] {F : TFun B.N (FB C)} {L : Dock B F}

/-- In a burst, invariance at a named battery region is equivalent
to coming from a cut with exactly that battery allowed. -/
theorem supports_iff (v : L.Burst) {d} (hd : 0 < d) (i) {X}
    (x : Sb (B.W.eval d X)) :
    (B.R.controller d).Supports (v.D.loc i) x ↔
      ∃ y, (v.amp hd).close i y = x := by
  refine WireSys.Amplifier.exact_support (v.dances hd) (v.full hd) ?_ i x
  intro Z z h
  obtain ⟨y, rfl⟩ := ((L.link hd).free_iff z).mp h
  exact ⟨y, v.base hd y⟩



variable (v : L.Burst) (i : v.D.Chart) {X Y : B.N}

theorem spin_iff {d} (hd : 0 < d) (g : Mor (B.W.eval d X) (B.W.eval d Y)) :
    (B.R.controller d).stored.Supports (v.D.loc i) g ↔ ∃ f, (v.amp hd).spin i f = g := by
  rw [← (B.R.controller d).supports_graph_iff, v.supports_iff hd]
  constructor
  · exact WireSys.Amplifier.lift_aux ((v.amp hd).socket i) g
  · rintro ⟨f, rfl⟩
    exact ⟨_, ((v.amp hd).socket i).graph f⟩

local notation "W" => v.K.bat i

private theorem spin_square {c d} (hc : 0 < c) (hd : 0 < d) (w : c ≤ d)
    (f : Mor (win d (F (W ⊗ₒ X))) (win d (F (W ⊗ₒ Y))))
    (g : Mor (win c (F (W ⊗ₒ X))) (win c (F (W ⊗ₒ Y)))) :
    down _ w ≫ₐ g = f ≫ₐ down _ w ↔
      B.W.down w X ≫ₐ (v.amp hc).spin i g = (v.amp hd).spin i f ≫ₐ B.W.down w Y := by
  let s : AT ((tLeft W).seq (eval F d).toAF) ((tLeft W).seq (eval F c).toAF) :=
    ⟨fun _ => down _ w, fun _ => (down_nat _ w).symm⟩
  let t : AT (B.W.eval d) (B.W.eval c) := ⟨_, fun f => B.W.down_nat w f⟩
  refine (s.graphSb_inc (X := X) (Y := Y) ..).symm.trans ?_
  refine (((v.amp hc).socket i).sb_le_sb).symm.trans ?_
  have e (r) : ((v.amp hc).socket i).sb ((down _ w).push r) =
      (t.app (bip X Y)).push (((v.amp hd).socket i).sb r) :=
    v.down_push hc w i r
  erw [e, Porthole.Emb.graph, Porthole.Emb.graph]
  exact t.graphSb_inc ..

/-- Displayed arrow `f` represents the active through arrow `a` after closing i,
i.e. exactly reproduces its coefficients on all positive windows. -/
@[expose] def PlaysThrough (f : Mor (W ⊗ₒ X) (W ⊗ₒ Y)) (a : B.W.Mat X Y) :=
  ∀ (d) (hd : 0 < d), (v.amp hd).tick i f = B.W.coeff a d

/-- Every supported through arrow on wires arises from an arrow on the wire tensor
the explicit battery, through all widths at once. -/
theorem exists_display {a : B.W.Mat X Y} (h : B.R.stored.Supports (v.D.loc i) a) :
    ∃ f, v.PlaysThrough i f a := by
  have each (d) : ∃ g : Mor (win d (F (W ⊗ₒ X))) (win d (F (W ⊗ₒ Y))),
      ∀ hd : 0 < d, (v.amp hd).spin i g = B.W.coeff a d := by
    by_cases hd : 0 < d
    · have hx : (B.R.controller d).stored.Supports (v.D.loc i) (B.W.coeff a d) := by
        intro m n e
        rw [B.R.controller_move, B.R.controller_move, ← B.R.coeff_move, ← B.R.coeff_move]
        exact congrArg (B.W.coeff · d) (h e)
      obtain ⟨g, e⟩ := (v.spin_iff i hd _).mp hx
      exact ⟨g, fun _ => e⟩
    · exact ⟨0, fun k => (hd k).elim⟩
  choose g hg using each
  have nat : ∀ {c d} (w : c ≤ d), down _ w ≫ₐ g c = g d ≫ₐ down _ w := by
    intro c d w
    rcases le_or_gt c 0 with hc | hc
    · have z : IsZeroA (eval F c (W ⊗ₒ Y)) :=
        len_faithful _ _ (by rw [len_eval, max_eq_right hc, zero_mul])
      exact (z.eq_to _).trans (z.eq_to _).symm
    let hd := hc.trans_le w
    rw [v.spin_square i hc hd w, hg d hd, hg c hc, B.W.coeff_down]
  obtain ⟨f, hf⟩ := L.full (FB.mkMor g nat)
  refine ⟨f, fun d hd => ?_⟩
  rw [← hg d hd]
  change (v.amp hd).spin i ((win d).map (F.map f)) = _
  rw [hf]; rfl

theorem display_iff (a : B.W.Mat X Y) :
    B.R.stored.Supports (v.D.loc i) a ↔ ∃ f, v.PlaysThrough i f a := by
  refine ⟨v.exists_display i, ?_⟩
  rintro ⟨f, h⟩ m n e
  apply B.W.coeff_ext
  intro d
  rcases le_or_gt d 0 with hd | hd
  · have z : IsZeroA (B.W.eval d Y) :=
      len_faithful _ _ (by rw [B.W.len_eval, max_eq_right hd, zero_mul])
    exact (z.eq_to _).trans (z.eq_to _).symm
  have hx := (v.spin_iff i hd (B.W.coeff a d)).mpr ⟨_, h d hd⟩
  rw [B.R.coeff_move, B.R.coeff_move, ← B.R.controller_move, ← B.R.controller_move]
  exact hx e

theorem exists_player (f : Mor (W ⊗ₒ X) (W ⊗ₒ Y)) :
    ∃ a, v.PlaysThrough i f a := by
  let g (d) : Mor (B.W.eval d X) (B.W.eval d Y) :=
    if hd : 0 < d then (v.amp hd).tick i f else 0
  have nat : B.W.Compatible g := by
    intro d c w
    rcases le_or_gt c 0 with hc | hc
    · have z : IsZeroA (B.W.eval c Y) :=
        len_faithful _ _ (by rw [B.W.len_eval, max_eq_right hc, zero_mul])
      exact (z.eq_to _).trans (z.eq_to _).symm
    have hd := hc.trans_le w
    unfold g
    rw [dite_eq_left hd, dite_eq_left hc]
    exact ((v.spin_square i hc hd w _ _).mp (down_nat _ _)).symm
  exact ⟨B.W.mkMat g nat, fun _ hd => by rw [B.W.coeff_mkMat]; unfold g; rw [dite_eq_left hd]⟩

end Low.Dock.Burst
end OAI.NumberTheory.Langlands
