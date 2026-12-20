module
public import OAI.NumberTheory.ShaAV.Line.CubeLaw
import OAI.NumberTheory.ShaAV.Line.Interpolation
import OAI.NumberTheory.ShaAV.PV.ProdIrred
import OAI.NumberTheory.ShaAV.PV.Proper

/-!
# Proof of the theorem of the cube

We give an elementary proof in the classical point-set framework over ℂ. The cube
argument itself is algebraic. The key tool `Line.extend_column` is a normalized
interpolation, regular near all fibers with trivial restriction.

Suppose a line on `X × Y × Z` is trivial on the faces at `x₀`, `y₀`, `z₀`.
We wish to show its restriction to every `Y`-fiber is trivial; this will suffice
by seesaw. That condition is closed on `X × Z`, so it suffices to give a nowhere
vanishing section on an open around the whole fiber at `(x₀, z₀)`, by properness
and irreducibility. To obtain this, start with the section along `{x₀} × Y × Z`.
Extend by interpolation, after twisting in the X direction, over an open in
`Y × Z` containing `Y × {z₀}`. Divide out a local frame of the twist.

This does not require constructing Picard varieties, cohomology of coherent sheaves,
or general base change theorems. In particular, the line-bundle facts used are proved
by the above elementary approach or in the preceding line files.
-/

namespace SAV.PV
namespace Line

variable {X Y Z : PV}

/-- If a frame is valid along one entire row, all row restrictions are trivial. -/
private lemma trivial_of_frame
    (L : (X.prod Y).Line) (hX : X.Irred) (hY : Y.Irred)
    (y₀ : Y) (f : X.prod Y → ℂ)
    (h : ∀ x, L.RegAt (x, y₀) f ∧ f (x, y₀) ≠ 0) :
    ∀ y, X.cls (row X Y y L) = 1 := by
  letI := Y.top
  letI := (X.prod Y).top
  haveI : IrreducibleSpace Y := hY
  let U := {p | L.RegAt p f ∧ f p ≠ 0}
  have ho : (X.prod Y).IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun _ hp => hp.1.eventually.and (hp.1.nz hp.2)
  let V := (Prod.snd '' Uᶜ)ᶜ
  have hv : y₀ ∈ V := by
    rintro ⟨⟨x, y⟩, hn, rfl⟩
    exact hn (h x)
  have hvd : Dense V :=
    (X.isClosedMap_snd Y _ ho.isClosed_compl).isOpen_compl.dense ⟨_, hv⟩
  have inc : V ⊆ {y | X.cls (row X Y y L) = 1} := by
    intro y hy
    have hu (x) : (x, y) ∈ U := by
      by_contra hn
      exact hy ⟨_, hn, rfl⟩
    exact cls_eq_one_iff.mpr ⟨_, fun x => (hu x).1.row, fun x => (hu x).2⟩
  exact fun y => (L.isClosed_trivial hX).closure_subset_iff.mpr inc (hvd y)

private lemma frame_family
    (L : (X.prod Y).Line) (x₀ : X)
    (h : Y.cls (col X Y x₀ L) = 1) :
    ∃ f, ∀ y, X.cls (row X Y y L) = 1 → L.RegAt (x₀, y) f ∧ f (x₀, y) ≠ 0 := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h
  obtain ⟨M, s, U, -, hU, he, hr⟩ := L.extend_column x₀ hu.mem
  obtain ⟨t, ht, hne⟩ := M.exists_frame x₀
  refine ⟨s / (t ∘ Prod.fst), fun y hy => ?_⟩
  have ht' : (constFam X Y M).RegAt (x₀, y) (t ∘ Prod.fst) :=
    RegAt.comp (X.reg_fst Y) ht
  have hdiv := (hr y (hU hy) x₀).div ht' hne
  rw [mul_div_cancel_left] at hdiv
  exact ⟨hdiv, div_ne_zero (by rw [he y (hU hy)]; exact hu.ne y) hne⟩

private lemma reg_swap (X Y Z : PV) :
    (Y.prod (X.prod Z)).Reg (X.prod (Y.prod Z)) (fun p => (p.2.1, p.1, p.2.2)) :=
  (Y.reg_snd _).fst.pair ((Y.reg_fst _).pair (Y.reg_snd _).snd)

end Line

open Line

/-- The seesaw and cube package. -/
public theorem cubeLaw : CubeLaw where
  isClosed_triv := isClosed_trivial
  seesaw := trivial_of_rows
  cube {X Y Z} L hX hY hZ x₀ y₀ z₀ hx hy hz := by
    obtain ⟨f, hf⟩ := frame_family L x₀ hx
    have hz' (y : Y) : X.cls (row X (Y.prod Z) (y, z₀) L) = 1 := by
      have h := cls_pull_one hz (row_reg X Y y)
      rw [← pull_comp
        ((X.reg_fst Y).pair ((X.reg_snd Y).pair (Reg.const _ _ z₀))) (row_reg X Y y)] at h
      exact h
    let L' := (Y.prod (X.prod Z)).pull (X.prod (Y.prod Z))
      (fun p => (p.2.1, p.1, p.2.2)) L
    have htriv : (Y.prod (X.prod Z)).cls L' = 1 := by
      refine L'.trivial_of_rows hY y₀ ?_ ?_
      · refine trivial_of_frame L' hY (X.irred_prod Z hX hZ) (x₀, z₀)
          (f ∘ (fun p => (p.2.1, p.1, p.2.2))) ?_
        intro y
        obtain ⟨hr, hn⟩ := hf (y, z₀) (hz' y)
        exact ⟨Line.RegAt.comp (reg_swap X Y Z) hr, hn⟩
      · unfold col L'
        rw [← pull_comp (reg_swap X Y Z) (col_reg Y (X.prod Z) y₀)]
        exact hy
    have h := cls_pull_one htriv (reg_swap Y X Z)
    unfold L' at h
    rw [← pull_comp (reg_swap X Y Z) (reg_swap Y X Z)] at h
    change (X.prod (Y.prod Z)).cls ((X.prod (Y.prod Z)).pull _ id L) = 1 at h
    rwa [pull_id] at h

end SAV.PV
