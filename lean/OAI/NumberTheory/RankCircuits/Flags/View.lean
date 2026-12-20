/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Receipt
public import OAI.NumberTheory.RankCircuits.Flags.Planes
public import OAI.NumberTheory.RankCircuits.Rich.Chart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open Obj

def views (C : HX G κ) (g : Scale) : Arena g where
  Obj := C.Chart g
  Pt := Chart.Point
  objSpace := Chart.space C
  ptSpace := (Flag.space C).witness
  weight := Chart.weight
  constant := Chart.constant
  pairing := fun {_} => Chart.pairing _
  legal_weight := Chart.legalPoint_weight
  legal_constant := Chart.legalPoint_const
  legal_pairing := Chart.legalPoint_pairing
  legal_sup := Chart.legalPoint_sup
  legal_inf := Chart.legalPoint_inf
  legal_add := Chart.legalPoint_add
  legal_smul := Chart.legalPoint_smul
  joint_nonempty := Chart.jointPoint _
  add_mono := Chart.addPoint_mono _
  superadd := Chart.pairing_superadd _
  sort_mono := Chart.pairing_sort _
  bounded := Chart.boundedPoint
  rSpace := Chart.rspace C g
  petit_ambient := Chart.petit_ambient
  rich_petit := Chart.rich_petit
  rich_add := Chart.rich_add
  rich_inf := Chart.rich_inf
  rich_sup := Chart.rich_sup
  rich_smul := Chart.rich_smul
  twoway_pairing := Chart.twoway_pairing

/-- Flag arena object. -/
abbrev View (C : HX G κ) (g : Scale) := (C.views g).Obj

end OAI.NumberTheory.RankCircuits.HX

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX HX.Obj HX.Chart
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} (V : (C.views g).Obj)

/-- Project a flag to a point. -/
def project (X : V.carrier.Flag) (hx : X.Fits g) : V.Pt := V.showFlag X hx

@[legal] theorem legal_project : Legal (@project G g κ C) := legal_showFlag

theorem exists_project (p : V.Pt) : ∃ X hx, V.project X hx = p := V.show_surj p

theorem projects {I : NSA.Obj} [Testable I] {v : I → C.View g} {p : ∀ i, (v i).Pt}
    (h : Legal p) :
    ∃ x : ∀ i, (v i).carrier.Flag, Legal x ∧ ∃ hx : ∀ i, (x i).Fits g,
      p = fun i => (v i).project (x i) (hx i) :=
  exists_showFlag h

section
variable {I : NSA.Obj.{3}} {v : I → C.View g} {p : ∀ i, (v i).Pt}

@[rich] theorem rich_project [C.Wealth] {x : ∀ i, (v i).carrier.Flag}
    {m : ∀ i, (x i).Fits g} (hv : Petit v) (hx : Richly x) :
    Richly (fun i => (v i).project (x i) (m i)) :=
  Chart.rich_showFlag hv hx

theorem rich_projects [C.Wealth] (hp : Richly p) :
    ∃ x : ∀ i, (v i).carrier.Flag, Richly x ∧ ∃ m : ∀ i, (x i).Fits g,
      p = fun i => (v i).project (x i) (m i) :=
  Chart.rich_reps hp

theorem petit_of_not (hp : Richly p) : ¬ C.Wealth → Petit p :=
  Chart.petit_of_not hp

end

theorem mass_eq : V.mass = V.read V.carrier.dim := V.weight_eq

variable {X Y : V.carrier.Flag} {hx : X.Fits g} {hy : Y.Fits g}

theorem project_le : V.project X hx ≤ V.project Y hy ↔ V.Tiny (X.over Y) := V.show_le

theorem project_eq : V.project X hx = V.project Y hy ↔ V.Tiny (X.d₁ Y) := V.show_eq

theorem project_mono (h : X ≤ Y) : V.project X hx ≤ V.project Y hy := V.show_mono h

theorem pair_project : (V.project X hx).pair (V.project Y hy) = V.read (X.pair Y) :=
  V.pairing_show

variable {a b : ℝˢ} {ma : G.Mod a} {mb : G.Mod b}

theorem project_const (m : g.Mod a) :
    V.project (V.carrier.const a ma) (Flag.fits_const m) = V.const (g.res a) :=
  V.show_const m

@[simp] theorem project_zero : V.project 0 Flag.fits_zero = 0 := by
  simpa using V.project_const g.mod_zero (ma := G.mod_zero)

theorem tr_project : (V.project X hx).tr = V.read X.tr := by
  have e := V.project_const g.mod_one (ma := G.mod_one); rw [Scale.res_one] at e
  rw [Pt.tr,← e,V.pair_project,Flag.pair_const,Scale.res_one,one_mul]

variable (hx hy)

theorem project_inf :
    V.project (X ⊓ Y) (hx.inf hy) = V.project X hx ⊓ V.project Y hy := V.show_inf hx hy

theorem project_sup :
    V.project (X ⊔ Y) (hx.sup hy) = V.project X hx ⊔ V.project Y hy := V.show_sup hx hy

theorem project_add :
    V.project (X + Y) (hx.add hy) = V.project X hx + V.project Y hy := V.show_add hx hy

theorem project_scale (m : g.Mod a) :
    V.project (X.scale a ma) (hx.scale m) = g.res a • V.project X hx :=
  V.show_scale hx m

theorem project_shift (m : g.Mod a) :
    V.project (X.shift a ma) (hx.shift m) = (V.project X hx).shift (g.res a) := by
  rw [Pt.shift, ← V.project_const m (ma := ma), ← project_add]; simp

theorem project_seg {t} (m : g.Mod t) :
    V.project (X.seg Y t) (hx.seg hy t) = (V.project X hx).seg (V.project Y hy) (g.res t) := by
  have u := (m.max g.mod_zero).min g.mod_one
  simp only [Flag.seg]
  rw [V.project_add (hx.scale (g.mod_one.sub u)) (hy.scale u),
    V.project_scale hx (g.mod_one.sub u),V.project_scale hy u,
    Scale.res_sub g.mod_one u,Scale.res_min (m.max g.mod_zero) g.mod_one,
    Scale.res_max m g.mod_zero,Scale.res_one,Scale.res_zero]
  rfl

theorem project_clip (m : g.Mod b) (n : 0 ≤ b) :
    V.project (X.clip b mb) (Flag.fits_clip m n) = (V.project X hx).clip (g.res b) := by
  simp only [Flag.clip,Flag.clamp]
  rw [V.project_inf (hx.sup (Flag.fits_const m.neg)) (Flag.fits_const m),
    V.project_sup hx (Flag.fits_const m.neg),V.project_const m.neg,V.project_const m,Scale.res_neg]
  rfl

variable {hx hy}

theorem box_project (m : g.Mod b) (h : X.box b) : (V.project X hx).box (g.res b) := V.show_box h m

theorem owe_zero_project : (V.project X hx).owe (V.project Y hy) 0 = V.read (X.over Y) := by
  rw [Pt.owe,Pt.shift_zero,← V.project_sup,tr_project,tr_project,Flag.over_eq,
    V.read_sub (V.small_tr (hx.sup hy)) (V.small_tr hy)]

theorem d₁_project : (V.project X hx).d₁ (V.project Y hy) = V.read (X.d₁ Y) := by
  rw [Pt.d₁,owe_zero_project,owe_zero_project,Flag.d₁,
    V.read_add (V.small_over hx hy) (V.small_over hy hx)]

theorem exists_project_box (m : g.Mod b) (n : 0 ≤ b) {p : V.Pt} (hp : p.box (g.res b)) :
    ∃ X hx, X.box b ∧ V.project X hx = p := by
  obtain ⟨x,hx,rfl⟩ := V.exists_project p
  exact ⟨_,_,Flag.clip_box n,(V.project_clip hx m n (mb := V.up m)).trans hp.clip⟩

theorem projects_box {I : NSA.Obj} [Testable I] {v : I → C.View g} {p : ∀ i, (v i).Pt}
    {r : I → ℝˢ} (m : ∀ i, g.Mod (r i)) (n : ∀ i, 0 ≤ r i)
    (hp : ∀ i, (p i).box (g.res (r i))) (l : Legal p)
    (lv : Legal v := by legal) (lr : Legal r := by legal) :
    ∃ x : ∀ i, (v i).carrier.Flag, Legal x ∧ (∀ i, (x i).box (r i)) ∧
      ∃ hx : ∀ i, (x i).Fits g, p = fun i => (v i).project (x i) (hx i) := by
  obtain ⟨x,lx,hx,rfl⟩ := projects l
  exact ⟨fun i => (x i).clip _ ((v i).up (m i)),by legal,fun i => Flag.clip_box (n i),
    fun i => Flag.fits_clip (m i) (n i),funext fun i =>
      (((v i).project_clip (hx i) (m i) (n i)).trans (hp i).clip).symm⟩

end OAI.NumberTheory.RankCircuits.Arena.Obj

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} (V : C.Obj)

/-- Fine, original unit. -/
abbrev fine : C.View G := ⟨V,1,zero_lt_one,by rtrop,le_rfl⟩

@[legal] theorem legal_fine : Legal (@fine G κ C) := by unfold fine; legal

@[simp] theorem carrier_fine : V.fine.carrier = V := rfl
@[simp] theorem unit_fine : V.fine.unit = 1 := rfl
@[simp] theorem read_fine (a) : V.fine.read a = a := by simp [Chart.read,Chart.rel]
@[simp] theorem mass_fine : V.fine.mass = V.dim := by rw [Arena.Obj.mass_eq,read_fine]

/-- Probability view on nonzero object. -/
abbrev prob (g : Scale) (le : g ≤ G) (d : 0 < V.dim) : C.View g :=
  ⟨V,V.dim,d,by rw [div_self d.ne']; rtrop,le⟩

@[legal] theorem legal_prob :
    Legal (fun V : C.Obj => V.prob g) := by unfold prob; legal

@[simp] theorem carrier_prob (le d) : (V.prob g le d).carrier = V := rfl
@[simp] theorem unit_prob (le d) : (V.prob g le d).unit = V.dim := rfl

@[simp] theorem mass_prob (le d) : (V.prob g le d).mass = 1 := by
  rw [Arena.Obj.mass_eq,carrier_prob]
  simp [Chart.read,Chart.rel,d.ne']

end OAI.NumberTheory.RankCircuits.HX.Obj
