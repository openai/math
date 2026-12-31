module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Book

/-!
# From Weil groups to ledgers
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open Langlands

open Langlands.CFT Langlands.WeilAtlas

variable {F E : GObj} {K L : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Group L] [TopologicalSpace L] [GalCompact L] {X : ClassFamily K} {Y : ClassFamily L}

abbrev fullBook (X : ClassFamily K) : Book K := ⟨X,fun _ => True,fun _ => trivial⟩

abbrev ledger (X : ClassFamily K) := (fullBook X).ledger

theorem full_norm (h : IsWeilBase X) : (fullBook X).Norm := fun _ _ a => h.cl_map a

theorem mark (X : ClassFamily K) (i : Posn F) (x) :
    (ledger X).mark i (inc K i x) = X.cl i.toClosureHom x := (fullBook X).mark i x

theorem inc_mem (X : ClassFamily K) (i : Posn F) (x) : inc K i x ∈ (ledger X).over i :=
  (over_iff ..).mpr ⟨_,rfl⟩

theorem sub_proj (X : ClassFamily K) {f : High F} {i : Posn E} {b : GArrow E F}
    (d : Cut f i b) (x) :
    d.sub (b.q (ZF.gal K i.toClosureHom x)) = (ledger X).proj f (inc K i x) :=
  (d.sub_q _).trans (congrArg f.q (ZF.galMap_gal K _ x))

theorem full_cyclic (h : IsWeilBase X) {f : High F} {i : Posn E} {b : GArrow E F}
    (d : Cut f i b) (x : TimeGroup K) {s} (gen : Generates s)
    (e : d.sub s = (ledger X).proj f x) :
    (ledger X).mark f.toArrow (x ^ b.base.degree) =
      IdeleClass.map b.base ((ledger X).mark i x) := by
  let A := ledger X
  let p := b.q.comp (ZF.gal K i.toClosureHom).toMonoidHom
  have lo (y) : d.sub (p y) = A.proj f (inc K i y) := sub_proj X d y
  have ker (y) : p y = 1 ↔ inc K i y ∈ A.over f.toArrow := by
    rw [← A.one_iff, ← lo, ← map_one d.sub, d.inj.eq_iff]
  have rich : A.Rich := Book.Norm.rich (full_norm h)
  let R : Relative p (classAct b.base) := {
    surj := b.onto.comp (ZF.gal_surjective K _)
    ψ y := A.mark f.toArrow (inc K i y)
    mul := by
      intro y z hy hz
      rw [map_mul]
      exact A.mul ((ker y).mp hy) ((ker z).mp hz)
    conj := by
      intro y z hz
      rw [map_div,map_mul,rich.conj f _ ((ker z).mp hz),← lo,classAct_apply,classAct_apply]
      rw [show (d.sub (p y)).toRingHom = (p y).toRingHom from
        RingHom.ext (fun _ => d.sub_apply _ _)] }
  have hx : x ∈ A.over i := (d.mem_sub _).mp ⟨_,e⟩
  obtain ⟨x,rfl⟩ := (over_iff ..).mp hx
  have gs : Generates (p x) := (d.inj (e.trans (lo x).symm)) ▸ gen
  rw [mark,← map_pow,← b.card]
  let a := MotionArc.incl K b.toClosureHom (congrArg Arrow.toClosureHom d.eq)
  have inc_a (y) : inc K i (a.map y) = inc K f.toArrow y := subtype_incl _ _ _
  have : Finite b.base.Gal := b.fin.gal
  refine (R.trace_generator x gs).symm.trans (Eq.trans ?_ (h.ver_cl a x))
  refine R.trace_ver _ _ a.map_injective ?_ ?_ x
  · ext y
    rw [MonoidHom.mem_ker,ker]
    constructor
    · rintro ⟨z,rfl⟩
      change inc K i (a.map z) ∈ _
      rw [inc_a]
      exact inc_mem X _ _
    · intro hy
      obtain ⟨z,hz⟩ := (over_iff ..).mp hy
      exact ⟨z,ZF.subtype_injective K _ ((inc_a z).trans hz)⟩
  · intro z
    change _ = (ledger X).mark f.toArrow (inc K i (a.map z))
    rw [inc_a,mark]
    rfl

theorem time_mark (h : IsWeilBase X) (x) :
    IdeleClass.time ℚ ((ledger X).mark base.toArrow x) = x.1 := by
  obtain ⟨x,rfl⟩ := (over_iff ..).mp ((ledger X).base_mem x)
  rw [mark]
  exact h.time_cl _ _

abbrev mkHigh {M : Type} [Field M] [NumberField M] [g : IsGalois ℚ M]
    (i : ClosureHom ℚ M) : High (pack M) := ⟨arrow i,(galois_iff _).mpr g⟩

theorem target (h : IsWeilBase X) : (ledger X).Target where
  coherent := Book.Norm.coherent (full_norm h)
  all _ := trivial
  cyclic := full_cyclic h
  toRich := Book.Norm.rich (full_norm h)
  surj f c := by
    obtain ⟨x,rfl⟩ := (h.isTopAb f.toClosureHom).surjective c
    exact ⟨_,inc_mem X _ _,mark X _ x⟩
  separates x hx := by
    apply h.separates
    intro M _ _ _ i
    obtain ⟨h1,h2⟩ := hx (mkHigh i)
    obtain ⟨y,rfl⟩ := (over_iff ..).mp h1
    rw [mark] at h2
    exact ⟨y,rfl,h2⟩
  proper := by
    apply isProperMap_of_comp_of_t2 ((ledger X).continuous _)
      (show Continuous (IdeleClass.time ℚ) by fun_prop)
    rw [show _ ∘ _ = _ from funext (time_mark h)]
    exact isProperMap_fst_of_compactSpace

end OAI.NumberTheory.Langlands.GlobalAssembly
