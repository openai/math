module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Rind
import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Shells

/-!
From a shell to tall well.

A literal point through depth gets through to the well,
provided the shell covers its label.
Conversely any reward strictly beyond the outer threshold
says the *marked* point was deep with marked label in the shell.
We can correct the marking to reach the literal footprint,
and also correct any blurring.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

open Wall
attribute [local instance 2000] Rise.sceneSMul

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q}

open MulOpposite

variable {g : Rise l Unit} {z : g.Tags}

private lemma scale (s : ℝ) :
    s • (.const 1 : (g.shape g.base).Depths) = .const s := by
  funext i j
  exact mul_one _

private lemma tall {w : Wing (g.solo z)} {a : ℝ} (ha : 0 < a)
    (W : Water g z) (hW : W.Valid)
    (unit : W.w = .const 1) (high : a < W.cap)
    (center : W.y = fun _ => w.x)
    (shell : letI := (l.setting Unit).action
      ∀ (j : (l.roster Unit).JAll) d, op j • (fun _ => d) ∈ W.U →
        ∃ k ∈ W.K, ∃ v, l.view d (1, (j*k) (), v) ∈ w.foot.trace) :
    Water.Tall w a W := by
  let := (g.scene g.base z).stringAction
  refine ⟨hW,unit,high,?_⟩
  intro x hx
  obtain ⟨j,hj,n⟩ := hW.hit ha.le hx
  obtain ⟨k,hk,v,hv⟩ := shell j x.label hj

  have nk := hW.stable _ (W.K.inv_mem hk)
  rw [unit,scale] at n nk
  have n' := (n.smul k⁻¹).trans (nk.mono (Shape.Depths.const_mono high.le))
  erw [← mul_smul, ← mul_inv_rev, center] at n'
  refine ⟨x.window (1, (j*k) (), v), ⟨hv,?_⟩,_,_,rfl⟩
  exact n' ()

private lemma high {w : Wing (g.solo z)} {b : ℝ}
    (W : Water g z) (hW : W.Valid)
    (unit : W.w = .const 1) (low : W.cap ≤ b)
    (center : W.y = fun _ => w.x)
    (x : (g.solo z).Pair) (hx : x ∈ w.tube b)
    (cov : (fun _ => x.label) ∈ W.U) :
    Water.reward W x = W.cap := by
  let := (l.setting Unit).action
  let := (g.scene g.base z).stringAction
  refine le_antisymm (hW.height_le _ _) (hW.le_height le_rfl ⟨1,?_,?_⟩)
  · rwa [op_one,one_smul]
  · erw [unit,scale,inv_one,one_smul,center]
    apply Scene.Near.mono _ (Shape.Depths.const_mono low)
    exact fun _ => hx.2

theorem bubble [HaveLocale] (l : S.Scope q) : Fountain l := by
  classical
  constructor
  intro g z w a b ha hb
  have hp : 0 < Real.log q :=
    Real.log_pos (by exact_mod_cast q.property.one_lt)
  obtain ⟨r,la,lb⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hp).mpr hb)
  let t := r * Real.log q
  have la : a < t := (div_lt_iff₀ hp).mp la
  have lb : t ≤ b := ((lt_div_iff₀ hp).mp lb).le
  let y : (g.scene g.base z).Strings := fun _ => w.x
  obtain ⟨K,B,hK,hB,le,stable,red⟩ := rinds y (ha.trans la)
  obtain ⟨n,U,pieces,cov,shell⟩ := shells w.foot hK hB.isCompact le
  let W (i : Fin n) : Water g z := ⟨y,U i,K,.const 1,t⟩
  have valid i : (W i).Valid := by
    obtain ⟨large,fixed,indep⟩ := pieces i
    rw [red] at indep
    exact
      { native := .const one_pos
        rat := fun _ _ => ⟨1,(Rat.cast_one (α := ℝ)).symm⟩
        cap_pos := ha.trans la
        cap_rat := ⟨r,rfl⟩
        large := large
        compact := hK.isCompact
        isOpen := hK.isOpen
        fixed := fixed
        independent := indep
        stable := fun j hj => by
          change (g.scene g.base z).Near (t • .const 1) _ _
          rw [scale]
          exact stable j hj }

  refine ⟨Finset.univ.image W, ?_, ?_⟩
  · intro _ hm
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hm
    exact tall ha _ (valid i) rfl la rfl (shell i)
  · intro x hx
    obtain ⟨i,hi⟩ := cov x.label hx.1
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),
      high _ (valid i) rfl lb rfl x hx hi⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
