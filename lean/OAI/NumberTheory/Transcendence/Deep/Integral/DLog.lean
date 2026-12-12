module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
public import OAI.NumberTheory.Transcendence.Deep.Integral.GroupsSh
public import OAI.NumberTheory.Transcendence.Deep.Integral.PDTools
public import OAI.NumberTheory.Transcendence.Deep.Integral.DLogCx
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Residue

/-!
# Logarithmic classes

Let A be a tray sheaf of some finite filtration length; M the
groupification of its log structure; R that of the residue log structure.
Construct a map R(global) → H¹(A) via the two-term complex [K→M],
where K is the kernel of M→R. On M the map into A is dlog, on K it is
the PD logarithm: K identifies with 1+J.

See `TraySh.dlogClass`.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence
namespace Tray

open Deep

variable (T : Tray)

/-- Reduction on groupifications. -/
abbrev gRed : T.log.G →* T.res.log.G := T.red.log.gMap

abbrev gRedAdd : Additive T.log.G →+ Additive T.res.log.G :=
  T.gRed.toAdditive

abbrev gKer := T.gRedAdd.ker

lemma surjective_gRed : Function.Surjective T.gRed :=
  T.red.log.gMap_surjective T.red_map_surjective

lemma gRed_ι (m) : T.gRed (T.log.ι m) = T.res.log.ι (T.redM m) :=
  T.red.log.gMap_ι _

private lemma m_exists (x : T.log.G) (h : T.gRed x = 1) :
    ∃ m, T.log.ι m = x := by
  obtain ⟨a,b,rfl⟩ := T.log.ι_surj x
  rw [map_div, gRed_ι, gRed_ι, div_eq_one] at h
  obtain ⟨v,rfl⟩ := T.red_eq_iff_twist.mp (T.res.log.ι_injective h)
  use T.twist v
  simp
/-- Element of the kernel belongs to the monoid itself. -/
@[no_expose] def gKerM (x : T.gKer) : T.log.M :=
  (m_exists T _ x.2).choose

lemma ι_gKerM (x : T.gKer) : T.log.ι (T.gKerM x) = x.1.toMul :=
  (m_exists T _ x.2).choose_spec

lemma gKerM_eq (x : T.gKer) (m) (h : T.log.ι m = x.1.toMul) : T.gKerM x = m :=
  T.log.ι_injective ((T.ι_gKerM x).trans h.symm)

lemma red_gKerM (x : T.gKer) : T.redM (T.gKerM x) = 1 := by
  apply T.res.log.ι_injective
  rw [← gRed_ι, ι_gKerM, map_one]
  exact x.2

lemma gKerM_zero : T.gKerM 0 = 1 := T.gKerM_eq _ _ (map_one _)

lemma gKerM_add (x y : T.gKer) : T.gKerM (x+y) = T.gKerM x * T.gKerM y :=
  T.gKerM_eq _ _ (by rw [map_mul, ι_gKerM, ι_gKerM]; rfl)

lemma mem_J_gKerM (x : T.gKer) : T.log.α (T.gKerM x) - 1 ∈ T.J := by
  rw [← T.red_eq, map_one]
  change T.red.ring (T.src.α (T.gKerM x)) = 1
  rw [← T.red.comm, show T.red.map _ = 1 from T.red_gKerM x, map_one]
variable {L L' : ℕ}

/-- PD logarithm on the kernel. -/
def gKerLog (h : T.At L) : T.gKer →+ T.deg0 where
  toFun x := pmLog T.pd L (T.log.α (T.gKerM x) - 1)
  map_zero' := by rw [gKerM_zero,map_one,sub_self,pmLog_zero]
  map_add' x y := by
    rw [gKerM_add,map_mul]
    simpa only [add_sub_cancel] using pmLog_mul _ _ (T.mem_J_gKerM x)
      (T.mem_J_gKerM y) (fun _ hi _ => h.dpow_zero (by exact_mod_cast hi.le))

lemma gKerLog_eq (h : T.At L) (x : T.gKer) :
    T.gKerLog h x = pmLog T.pd L (T.log.α (T.gKerM x) - 1) := rfl

lemma d_gKerLog (h : T.At L) (x : T.gKer) :
    T.d (T.gKerLog h x) = T.dlog (T.gKerM x) := by
  let m := T.gKerM x
  have hs : T.log.α m - 1 ∈ T.J := T.mem_J_gKerM x
  let g : T.deg0 →+ T :=
    { toFun := fun a => a • T.dlog m
      map_zero' := zero_smul ..
      map_add' := fun _ _ => add_smul .. }
  refine (d_pmLog T.pd L hs (h.dpow_zero le_rfl hs)
    (T.d.comp T.incl0.toAddMonoidHom) g ?_).trans (one_smul ..)
  intro i
  rw [add_sub_cancel]
  change T.d ↑(T.pd _ _) = (_ : T.deg0) • T.dlog m
  rw [T.d_dpow i hs,mul_smul, ← T.d_α]
  simp

/-- dlog on the groupification. -/
def gDLog : Additive T.log.G →+ T.cx.E 1 :=
  MonoidHom.toAdditiveLeft
    (T.log.gLift
      { toFun := fun m => Multiplicative.ofAdd ⟨T.dlog m,T.dlog_mem m⟩
        map_one' := GA.Piece.ext T.dlog_one
        map_mul' := fun _ _ => GA.Piece.ext (T.dlog_mul ..) })

lemma gDLog_ι (m : T.log.M) :
    T.gDLog (.ofMul (T.log.ι m)) = ⟨T.dlog m,T.dlog_mem m⟩ := by
  simp [gDLog]
  rfl

lemma gDLog_ker (x : T.gKer) :
    (T.gDLog x.1 : T) = T.dlog (T.gKerM x) := by
  have : x.1 = Additive.ofMul (T.log.ι (T.gKerM x)) := by rw [ι_gKerM]; rfl
  rw [this, T.gDLog_ι]

private lemma as_ratio (x : Additive T.log.G) :
    ∃ a b, x = Additive.ofMul (T.log.ι a) - Additive.ofMul (T.log.ι b) :=
  T.log.ι_surj x.toMul

lemma d_gDLog (x) : T.d (T.gDLog x) = 0 := by
  obtain ⟨a,b,rfl⟩ := as_ratio T x
  rw [map_sub, CDGA.cx_val_sub,map_sub,gDLog_ι,gDLog_ι]
  exact sub_eq_zero.mpr ((T.d_dlog a).trans (T.d_dlog b).symm)

namespace Hom
variable {T} {S : Tray} (u : T.Hom S)

lemma gRed_natural (x : T.log.G) :
    S.gRed (u.log.gMap x) = u.res.log.gMap (T.gRed x) := by
  obtain ⟨a,b,rfl⟩ := T.log.ι_surj x
  simp only [map_div, Prelog.Hom.gMap_ι]
  exact congrArg₂ (· / ·) (congrArg _ (u.res_red_map a).symm)
    (congrArg _ (u.res_red_map b).symm)

lemma gDLog_natural (x : Additive T.log.G) :
    S.gDLog (u.log.gMap.toAdditive x) = u.toCDGA.cx.f 1 (T.gDLog x) := by
  have basic (a) : S.gDLog (u.log.gMap.toAdditive (Additive.ofMul (T.log.ι a))) =
      u.toCDGA.cx.f 1 (T.gDLog (Additive.ofMul (T.log.ι a))) := by
    change S.gDLog (Additive.ofMul (u.log.gMap (T.log.ι a))) = _
    rw [Prelog.Hom.gMap_ι,gDLog_ι,gDLog_ι]
    exact CDGA.e_ext (u.map_dlog a).symm
  obtain ⟨a,b,rfl⟩ := as_ratio T x
  simp only [map_sub,basic]

lemma gKerLog_natural (h : T.At L) (h' : S.At L')
    (x : T.gKer) (y : S.gKer) (w : y.1.toMul = u.log.gMap x.1.toMul) :
    S.gKerLog h' y = u.f0 (T.gKerLog h x) := by
  have e : S.gKerM y = u.map (T.gKerM x) :=
    S.gKerM_eq y _ ((u.log.gMap_ι _).symm.trans (by rw [ι_gKerM,w]))
  rw [gKerLog_eq,gKerLog_eq,
    pmLog_resize T.pd (le_max_left L L') _ (fun i hi =>
      h.dpow_zero (by exact_mod_cast hi.le) (T.mem_J_gKerM x)),
    pmLog_resize S.pd (le_max_right L L') _ (fun i hi =>
      h'.dpow_zero (by exact_mod_cast hi.le) (S.mem_J_gKerM y)),
    map_pmLog u.f0 T.pd S.pd _ _ (fun i => u.map_dpow i (T.mem_J_gKerM x)),
    map_sub,map_one,e,u.comm]

end Hom
end Tray

namespace TraySh

variable {S : Site} {T : Site} (A : TraySh S) {L : ℕ}

def gRed : A.src.log.gAb.Hom A.res.log.gAb where
  app p := (A.stalk p).gRedAdd
  map := by
    have h := A.red.log.good_gMap
    rw [Geom.pull_id] at h
    exact h

def gDLog : A.src.log.gAb.Hom (A.cdga.cx.term 1) where
  app p := (A.stalk p).gDLog
  map := by
    apply (A.src.log.gMap_add_iff' _).mpr
    intro U s hs
    exact (A.map_dlog hs).congr fun p x =>
      congrArg GA.Piece.val ((A.stalk p).gDLog_ι (s p x)).symm

lemma good_pmLog {U : S.Obj} (s : A.src.A.Fam U) (hs : A.src.A.Good s)
    (hj : ∀ p x, s p x ∈ (A.stalk p).J) (k : ℕ) :
    A.src.A.Good (fun p x => Deep.pmLog (A.stalk p).pd k (s p x)) := by
  unfold Deep.pmLog
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact A.src.A.sheets.good_zero _
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    have hγ : A.src.A.sheets.Good (fun p x => (A.stalk p).pd (k+1) (s p x)) :=
      A.map_pd (k+1) (s := fun p x => ⟨_, hj p x⟩) hs
    exact ih.add ((((A.src.A.sheets.good_one U).neg.pow k).mul
      (A.src.A.sheets.good_natCast U k.factorial)).mul hγ)

def gKerLog (h : A.At L) : A.gRed.kernel.Hom (A.cdga.cx.term 0) where
  app p := (A.stalk p).gKerLog (h p)
  map := by
    intro U s hs
    have hm : A.src.log.sheets.Good (fun p x => (A.stalk p).gKerM (s p x)) :=
      A.src.log.good_ι.reflect (fun p => (A.stalk p).log.ι_injective)
        ((A.gRed.kernelι.map hs).congr fun p x => ((A.stalk p).ι_gKerM (s p x)).symm)
    exact A.good_pmLog _ ((A.src.log.good hm).sub (A.src.A.sheets.good_one U))
      (fun p x => (A.stalk p).mem_J_gKerM _) L

def dlogConnecting (h : A.At L) : CxSh.Connecting A.gRed A.cdga.cx where
  ge p := (A.stalk p).isGE_zero (A.stalk p).nonneg
  surj p := (A.stalk p).surjective_gRed
  h₀ := A.gKerLog h
  h₁ := A.gDLog
  comm₀ := AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x =>
    CDGA.e_ext (((A.stalk p).d_gKerLog (h p) x).trans ((A.stalk p).gDLog_ker x).symm))
  comm₁ := AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x =>
    CDGA.e_ext ((A.stalk p).d_gDLog x))

/-- The dlog class of a section of the groupified residue.
Raw input; meaningful for global sections (`gGlobal`). -/
def dlogClass (h : A.At L) (x : A.res.log.GRaw) : A.cdga.cx.Rsections.H 1 :=
  (A.dlogConnecting h).δ x

lemma dlogClass_mul (h : A.At L)
    {x y} (hx : A.res.log.gGlobal x) (hy : A.res.log.gGlobal y) :
    A.dlogClass h (x*y) = A.dlogClass h x + A.dlogClass h y :=
  (A.dlogConnecting h).δ_add hx hy

variable {A} {B : TraySh T} {f : Geom T S} {L' : ℕ}

lemma Map.dlogClass (u : Map f A B) (h : A.At L) (h' : B.At L')
    {x} (hx : A.res.log.gGlobal x) :
    u.cdga.cx.rg.H 1 (A.dlogClass h x) =
      B.dlogClass h' (u.res.log.gRawMap x) :=
  (A.dlogConnecting h).map_δ (B.dlogConnecting h') u.cdga.cx
    u.src.log.gAb u.res.log.gAb
    (fun p b => (u.app p).gRed_natural b)
    (fun p b => (u.app p).gDLog_natural b)
    (fun p x y w => (u.app p).gKerLog_natural (h _) (h' _) x y w) hx

/-- Criterion that a cocycle of global sections computes the dlog class. -/
lemma dlogClass_of_global (h : A.At L)
    {x} (hx : A.src.log.gGlobal x)
    (s : A.cdga.cx.globalCx.E 1)
    (hs : ∀ p, (A.cdga.cx.sectionEval (Sh.const S Unit) p ()).f 1 s =
      (A.stalk p).gDLog (.ofMul (x p))) :
    A.dlogClass h (A.red.log.gRawMap x) =
      A.cdga.cx.Rsections.cl (A.cdga.cx.intoRsections.f 1 s) :=
  ((A.dlogConnecting h).rep_of_global x hx s (fun p => (hs p).symm)).δ_eq

end TraySh
end OAI.NumberTheory.Transcendence
