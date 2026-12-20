/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Pi
public import OAI.NumberTheory.RankCircuits.Flags.Batch
public import OAI.NumberTheory.RankCircuits.Flags.Reads
public import OAI.NumberTheory.RankCircuits.Flags.Iso
public import OAI.NumberTheory.RankCircuits.Flags.Via

/-!
# Assembling flag coordinates
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open HX.Obj
variable (V W : (C.views g).Obj) (I : NSA.Obj.{0}) [G.Small I]

structure Loom where
  iso : (Πₕ _ : I, V.carrier) ≃ₕ W.carrier
  unit : W.unit = G.res (hcard I) * V.unit

variable {V W I}

namespace Loom
variable (D : V.Loom W I)

def raw (x : I → V.carrier.Flag) (lx : Legal x := by legal) : W.carrier.Flag :=
  D.iso.move (Flag.pi x (by legal) lx)

@[legal] theorem legal_raw : Legal (@raw G g κ C V W I _ D) := by unfold raw; legal

theorem within_raw {x : I → V.carrier.Flag} {a b} (h : ∀ i, (x i).Within a b)
    (lx : Legal x := by legal) : (D.raw x lx).Within a b :=
  (Flag.within_pi h).move _

variable [HFinite I] [Nonempty I]

include D in
theorem reads_sum (f : I → G.R) (p : I → g.R) (h : ∀ i, V.Reads (f i) (p i))
    (l : Legal f := by legal) :
    W.Reads (Scale.sum f) (ravg p) := by
  let b i := V.rel (f i)
  have lb : Legal b := by legal
  have e : W.rel (Scale.sum f) = ravg b := by
    rw [Chart.rel,D.unit,ravg,rexpect_unif lb]
    simp only [b,Chart.rel,div_eq_inv_mul]
    rw [Scale.sum_mul.{0} _ l]
    ring
  rw [reads_iff,e]
  obtain ⟨a,k⟩ := lb.approxRes
  have j (i : I) : a i =ₐ[g.v] (p i).val := by
    have e : g.Tiny ((b i).val - (p i).val) := V.reads_iff.mp (h i)
    rtrop [k i,V.le]
  rtrop [V.le,reval_approx (HDist.measure (HDist.unif I)) (by legal) k,
    reval_approx (HDist.measure (HDist.unif I)) (by legal) j]

variable [g.Small I]

def Relation (p : (V.batch I).Pt) (q : W.Pt) : Prop :=
  ∃ x : I → V.carrier.Flag, ∃ l : Legal x,
    (∀ i, V.Projects (x i) (p.atIdx i)) ∧ W.Projects (D.raw x l) q

theorem select {J : Probe} (p : J → (V.batch I).Pt) (l : Plot p) :
    ∃ q, Plot q ∧ ∀ j, D.Relation (p j) (q j) := by
  obtain ⟨a,n,b⟩ := Pt.bounded (by legal) l.asLegal
  let t := max 0 a.val
  have et : g.Mod t ∧ 0 ≤ t ∧ g.res t = a := by unfold t; rtrop
  obtain ⟨x,lx,h⟩ := select2 (J := fun _ : J => I) (by legal)
    (fun j i y => V.Projects y ((p j).atIdx i) ∧ y.box t) (by
      intro K _ j lj i li
      obtain ⟨x,lx,bx,fx,e⟩ := projects_box (r:=fun _ => t)
        (p := fun k => (p (j k)).atIdx (i k)) (fun _ => by rtrop) (fun _ => by rtrop)
        (fun k => by rw [show g.res t = a by rtrop]; exact (Pt.batch_box_iff ..).mp (b _) _)
        (by legal)
      exact ⟨x,lx,fun k => ⟨⟨fx k,congrFun e.symm k⟩,bx k⟩⟩)
  have hx := plot_iff_legal.mpr lx
  have fit (j : J) : (D.raw (x j) (hx.legal j)).Fits g :=
    ⟨_,et.1, D.within_raw (fun i => (h j i).2) _⟩
  exact ⟨fun j => W.project _ (fit j),by legal,
    fun j => ⟨_,_,fun i => (h j i).1,W.projects_project ..⟩⟩

theorem total (p) : ∃ q, D.Relation p q := by
  obtain ⟨q,_,h⟩ := D.select (J :=
    ⟨fixed PUnit,by exact ⟨by standardize; infer_instance,0,by standardize; simp⟩⟩) (fun _ => p) (by legal)
  exact ⟨_,h (std .unit)⟩

def map (p) := (D.total p).choose

theorem spec (p) : D.Relation p (D.map p) := (D.total p).choose_spec

variable {D} {p p' : (V.batch I).Pt} {q q' : W.Pt}

namespace Relation

theorem mono (h : D.Relation p q) (k : D.Relation p' q') (e : p ≤ p') : q ≤ q' := by
  obtain ⟨x,_,hx,h⟩ := h
  obtain ⟨y,_,hy,k⟩ := k
  rw [h.le_iff k,← W.reads_zero_iff,raw,raw,Iso.over_move,Flag.over_pi,
    ← ravg_const (I:=I) 0]
  exact D.reads_sum _ _ (fun i => V.reads_zero_iff.mpr (((hx i).le_iff (hy i)).mp (e i)))

theorem pair (h : D.Relation p q) (k : D.Relation p' q') :
    q.pair q' = p.pair p' := by
  obtain ⟨x,_,hx,h⟩ := h
  obtain ⟨y,_,hy,k⟩ := k
  rw [← (h.pair k).2,raw,raw,Iso.pair_move,Flag.pair_pi]
  exact (D.reads_sum _ _ (fun i => (hx i).pair (hy i))).2

theorem eq (h : D.Relation p q) : D.map p = q :=
  le_antisymm ((D.spec p).mono h le_rfl) (h.mono (D.spec p) le_rfl)
end Relation

variable (D)

@[legal] theorem legal_map : Legal D.map := by
  legal_intro J p l
  obtain ⟨q,k,h⟩ := D.select p l
  rw [funext fun j => (h j).eq]
  exact k

theorem embeds : Embeds D.map where
  d p q := by
    rw [Pt.d,Pt.d,(D.spec p).pair (D.spec p),(D.spec p).pair (D.spec q),
      (D.spec q).pair (D.spec q)]
  mono := fun {_ _} => (D.spec _).mono (D.spec _)
  const a := by
    have m := V.up_val a
    refine Relation.eq ⟨fun _ => V.carrier.const a.val m,by legal,
      fun _ => Projects.const V (by rtrop) m,?_⟩
    convert Projects.const W (a := a) (by rtrop) m using 1
    rw [raw,← D.iso.move_const,D.iso.move_inj]
    ext1 t
    simp only [Flag.cut_pi, Flag.cut_const]; split <;> simp (disch := licit)

theorem projects (x : I → V.carrier.Flag) (h : ∀ i, V.Projects (x i) (p.atIdx i))
    {b} (m : g.Mod b) (bx : ∀ i, (x i).box b) (lx : Legal x := by legal) :
    W.Projects (D.raw x lx) (D.map p) :=
  have fit : (D.raw x lx).Fits g := ⟨_,m,D.within_raw bx⟩
  ⟨fit, (Relation.eq ⟨x,lx,h,W.projects_project ..⟩).symm⟩

end Loom
end OAI.NumberTheory.RankCircuits.Arena.Obj
