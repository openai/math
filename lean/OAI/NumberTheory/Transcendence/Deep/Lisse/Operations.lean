module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.Basic
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Near
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Finite.Prod

/-!
# Local systems: operations and functoriality

Products, pullbacks, and the induced operations on finite paths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site} {U V : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*} {d : ∀ i, Sheets (D i)}
variable {I : Type*} {J : Type*}
variable {R : Site}

namespace Sheets

theorem isLocal_const (S : Site) (I : Type*) : (const S I).IsLocal := by
  intro p
  obtain ⟨U, x⟩ := S.inhabited p
  exact ⟨U, x.some, fun _ _ => .refl I, fun i => global_const S i U⟩

theorem lisse_const (S : Site) (I : Type*) [Finite I] : (const S I).Lisse :=
  ⟨isLocal_const _ _, fun _ => inferInstance⟩

def Frame.prod (e : a.Frame U I) (f : b.Frame U J) : (a.prod b).Frame U (I × J) where
  equiv p x := (e p x).prodCongr (f p x)
  good ij := ⟨e.good ij.1, f.good ij.2⟩

theorem IsLocal.prod (ha : a.IsLocal) (hb : b.IsLocal) : (a.prod b).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame p
    obtain ⟨V, y, g, f, -⟩ := hb.refine_frame x
    exact ⟨V, y, _, ⟨(e.res g).prod f⟩⟩

theorem Lisse.prod (ha : a.Lisse) (hb : b.Lisse) : (a.prod b).Lisse where
  isLocal := ha.isLocal.prod hb.isLocal
  finite p := have := ha.finite p; have := hb.finite p; inferInstance

def Frame.pi {M : ι → Type*} (e : ∀ i, (d i).Frame U (M i)) :
    (pi d).Frame U (∀ i, M i) where
  equiv p x := Equiv.piCongrRight fun i => e i p x
  good m i := (e i).good (m i)

theorem family_frame (hd : ∀ i, (d i).IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : ∀ i, (d i).Frame U (D i p)),
      ∀ i, e i p x = .refl _ := by
  choose V y e he using fun i => (hd i).frame p
  obtain ⟨U, x, f, h⟩ := S.refine_family y
  exact ⟨U, x, fun i => (e i).res (f i), fun i => by simp [Frame.res, h, he]⟩

theorem IsLocal.pi (hd : ∀ i, (d i).IsLocal) : (pi d).IsLocal :=
  of_frames fun p => let ⟨_, x, e, _⟩ := family_frame hd p; ⟨_, x, _, ⟨.pi e⟩⟩

theorem Lisse.pi (hd : ∀ i, (d i).Lisse) : (pi d).Lisse where
  isLocal := IsLocal.pi fun i => (hd i).isLocal
  finite p := have := fun i => (hd i).finite p; inferInstance

def Frame.pull (e : a.Frame U I) (f : Geom R S) {V : R.Obj} (u : (f.over U).Sec V) :
    (f.pullSheets a).Frame V I where
  equiv p x := e (f p) (u p x)
  good i := f.pull_good u.good (e.good i)

theorem IsLocal.pull (ha : a.IsLocal) (f : Geom R S) : (f.pullSheets a).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame (f p)
    obtain ⟨V, y, u, hu, -⟩ := (f.over U).exists_good x
    exact ⟨V, y, _, ⟨e.pull f (mkSec _ u hu)⟩⟩

theorem Lisse.pull (ha : a.Lisse) (f : Geom R S) : (f.pullSheets a).Lisse :=
  ⟨ha.isLocal.pull f, fun p => ha.finite (f p)⟩

end Sheets

namespace Site.FPath

variable {p q : S.pt}
open Sheets

theorem tr_prod (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) :
    g.tr (ha.prod hb) = (g.tr ha).prodCongr (g.tr hb) := by
  ext v : 1
  exact Prod.ext (g.tr_map (ha.prod hb) ha (map_fst a b) v).symm
    (g.tr_map (ha.prod hb) hb (map_snd a b) v).symm

theorem tr_pi (g : S.FPath p q) (hd : ∀ i, (d i).Lisse) :
    g.tr (Lisse.pi hd) = Equiv.piCongrRight (fun i => g.tr (hd i)) := by
  ext v i
  exact (g.tr_map (Lisse.pi hd) (hd i) (map_eval d i) v).symm

theorem tr_map₂ (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) (hc : c.Lisse)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (v : A p) (w : B p) :
    g.tr hc (f p v w) = f q (g.tr ha v) (g.tr hb w) := by
  simpa [tr_prod _ ha hb] using g.tr_map (ha.prod hb) hc hf.uncurry (v, w)

variable [∀ p, AddCommGroup (A p)] [hadd : a.Additive] in
def trAdd (g : S.FPath p q) (ha : a.Lisse) : A p ≃+ A q :=
  ⟨g.tr ha, g.tr_map₂ ha ha ha hadd.add⟩

@[simp] theorem trAdd_toEquiv [∀ p, AddCommGroup (A p)] [a.Additive]
    (g : S.FPath p q) (ha : a.Lisse) : (g.trAdd ha).toEquiv = g.tr ha := rfl

theorem tr_congr (g : S.FPath p q) {a' : Sheets A} (e : a = a') (ha : a.Lisse) (ha' : a'.Lisse) :
    g.tr ha = g.tr ha' := by subst a'; rfl


theorem tr_global (g : S.FPath p q) (ha : a.Lisse)
    {s : ∀ r, A r} (hs : a.Global s) : g.tr ha (s p) = s q :=
  g.tr_hom (lisse_const S Unit) ha (mkGlobal a s hs) ()

@[simp]
theorem tr_const (g : S.FPath p q) (I : Type*) [Finite I] :
    g.tr (lisse_const S I) = .refl _ := by
  ext i
  exact g.tr_global _ (global_const S i)

end Site.FPath

namespace Geom

open Site.FPath

variable (f : Geom R S) {p q r : R.pt}

/-- Action of a geometric map on finite paths. -/
def sendPath (g : R.FPath p q) : S.FPath (f p) (f q) where
  test t := g.tr (t.lisse.pull f)
  natural {_ _} k v := g.tr_hom _ _ (f.pullHom k) v

@[simp]
theorem sendPath_tr (g : R.FPath p q) (ha : a.Lisse) :
    (f.sendPath g).tr ha = g.tr (ha.pull f) := by
  ext v
  apply (ha.model.equiv (f q)).injective
  simp only [Site.FPath.tr, sendPath, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact g.tr_map (ha.pull f) (ha.model.test.lisse.pull f) (f.pull_map ha.model.to_map) v

@[simp]
theorem sendPath_refl (p : R.pt) : f.sendPath (.refl p) = .refl _ := by ext; simp

@[simp]
theorem sendPath_symm (g : R.FPath p q) :
    f.sendPath g.symm = (f.sendPath g).symm := by ext; simp

theorem sendPath_trans (g : R.FPath p q) (h : R.FPath q r) :
    f.sendPath (g.trans h) = (f.sendPath g).trans (f.sendPath h) := by ext; simp

theorem sendPath_comp {T : Site} (e : Geom S T) (g : R.FPath p q) :
    (e.comp f).sendPath g = e.sendPath (f.sendPath g) := by
  apply Site.FPath.ext
  intros
  erw [sendPath_tr, sendPath_tr, sendPath_tr]
  exact g.tr_congr (e.pull_comp f _) _ _

theorem sendPath_id (g : R.FPath p q) : (id R).sendPath g = g := by
  apply Site.FPath.ext
  intros
  rw [sendPath_tr]
  exact g.tr_congr (pull_id _) _ _

end Geom

end OAI.NumberTheory.Transcendence
