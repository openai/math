module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cutting
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.ShaFiniteness.FS.Menu

/-!
# Section strips in a cutting

We work at variable internal widths, not just standard widths: powers and
shift operators need only realize their costs up to infinitesimal error.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


structure Strip (u : Cutting) (x : ℝˢ) where
  width : u.z.Width x
  bdd : x ≼ 1
  B : u.W.Bundle
  link : u.rc.Link (u.z.sec x) B

variable {u : Cutting} {x : ℝˢ}

namespace Strip

theorem exists_of (u : Cutting) (h : 0 ≤ x) (b : x ≼ 1) : Nonempty (Strip u x) := by
  have hx : u.z.Width x := ⟨h, by trop⟩
  have f : RC.Fits (u.z.sec x) :=
    ⟨by rw [u.z.dim_V hx]; rtrop, by rw [u.z.sec_vol]; trop,
     ⟨0, by trop, fun X => .of_le (u.z.sec_upper X)⟩⟩
  obtain ⟨B,⟨l⟩⟩ := u.rc.has _ f
  exact ⟨⟨hx,b,B,l⟩⟩

variable (X : Strip u x)

theorem vol : HasSt x X.B.obj.vol := by
  have h := X.link.cold.st_vol
  rw [u.z.dim_V X.width] at h
  rtrop only [X.bdd, h]

theorem semistable : X.B.Semistable :=
  X.link.semistable (fun U => .of_le (u.z.sec_upper U)) (by rw [u.z.sec_vol]; trop)

def ev (s : Stamp) : X.B.obj ⟶ₒ (u.plate s).obj :=
  X.link.cold.map (u.tile s).cold (u.z.ev (lip s) x)

def ey (s : Stamp) (v : FinPlace u.d.K) :
    X.B.loc v ⟶ₜ (u.plate s).loc v :=
  (X.link.hot v).map ((u.tile s).hot v) (u.z.ey (lip s) (std v.1) x)

theorem sync (s w v) : X.B.Sync ((u.plate s).can w) (X.ev s) v (X.ey s v) := by
  have h : X.B.Sync ((u.tile s).can w) (X.ev s) v (X.ey s v) :=
    X.link.sync ((u.tile s).link w) v
      (u.z.slot_spec_ev (u.lip_live s) (u.has v.1) X.width (std w))
  exact WC.Bundle.Sync.recoat (A := X.B) (B := (u.tile s).can w) (a := X.B.coat) (b := (u.plate s).coat w) h
    (X.B.spec_id v).sync ((u.wrap s).dress.inv w v).sync

theorem res_ev {s t} (h : t ≤ s) : (u.res s t).comp (X.ev s) = X.ev t := by
  change ((u.tile s).cold.map (u.tile t).cold _).comp
    (X.link.cold.map (u.tile s).cold (u.z.ev _ _)) = _
  rw [← RC.Cold.Link.map_comp, u.z.res_ev (u.lip_live s) (lip_mono h) X.width]
  rfl

theorem ev_inj (s : Stamp) (h : x ≤ std s.width) :
    Function.Injective (X.ev s) :=
  X.link.cold.injective (u.tile s).cold
    (u.z.ev_inj (u.lip_live s) X.width (by rw [Play.lip_mu]; exact .of_le h))

theorem ev_surj (s : Stamp) (h : std s.width ≤ x) :
    Function.Surjective (X.ev s) :=
  X.link.cold.surjective (u.tile s).cold
    (u.z.ev_surj (u.lip_live s) X.width (by rw [Play.lip_mu]; exact .of_le h))

theorem faithful : ∃ s : Stamp, Function.Injective (X.ev s) := by
  obtain ⟨r,h⟩ := bdd_by_real X.bdd
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine ⟨Stamp.long n, X.ev_inj _ ((le_abs_self _).trans (h.trans ?_))⟩
  rw [Stamp.long_width]
  change std r ≤ (std (n + 1 : ℝ) : ℝˢ)
  standardize
  linarith

theorem integral {w : ℝ} (s : Stamp) (h : x ≤ std w) :
    X.B.Integral ((u.plate s).can w) (X.ev s) := by
  have k (t : Stamp) : X.B.Integral ((u.old t).can w) (X.ev t) := by
    have q := u.z.slot_ev (u.lip_mod t) X.width (y := std w) (by trop) (.of_le h)
    exact X.link.integral ((u.tile t).link w) (u.z.ev (lip t) x) (by rtrop only [q.pole])
  rw [← X.res_ev (u.wrap s).le]
  exact ((u.wrap s).dress.integral w).comp (k _)

end Strip

def screen (w : ℝ) : ℝˢ := std (max w 0)

theorem st_screen {w : ℝ} (hw : 0 ≤ w) : HasSt (screen w) w := by
  rw [screen, max_eq_left hw]
  exact .of_std w

namespace Cutting
variable (u : Cutting)

def band (w) : Strip u (screen w) :=
  Classical.choice (Strip.exists_of u
    (by rw [screen]; standardize; exact le_max_right ..)
    (by rw [screen]; trop))

theorem vol (w) : (u.band w).B.obj.vol = max w 0 :=
  (u.band w).vol.unique (HasSt.of_std _)

theorem gone {w} (hw : w ≤ 0) (x : (u.band w).B.obj) : x = 0 := by
  have e : (⊤ : (u.band w).B.obj.Cut) = ⊥ :=
    len_eq_zero.mp ((u.vol w).trans (max_eq_right hw))
  exact show x ∈ (⊥ : (u.band w).B.obj.Cut) from e ▸ Stage.Obj.Cut.mem_top

theorem vanish {w} (hw : w ≤ 0) (s) : (u.band w).ev s = 0 := by
  ext x; rw [u.gone hw x,map_zero,map_zero]

theorem ev_integral (s w) :
    (u.band w).B.Integral ((u.plate s).can w) ((u.band w).ev s) := by
  rcases le_total 0 w with h|h
  · exact (u.band w).integral s (by rw [screen,max_eq_left h])
  · rw [u.vanish h]
    exact WC.Bundle.integral_zero ..

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
