module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Wool

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open NumberField

namespace Hecke
variable {K : Type} [Field K] [NumberField K]

structure Dry (H : Hecke K) (p : Nat.Primes) : Prop where
  flat : Flat K p
  disj : Disjoint H.F.bad (above K p)
  away : Away (above K p) H.pad
  hush : H.χ (matP K p) = 0

namespace Dry
variable {H : Hecke K} {p : Nat.Primes} (d : Dry H p)

private abbrev Tuple (K : Type) [Field K] (p : Nat.Primes) := Emb K → ZMod p

private def rep (d : Dry H p) (f : Tuple K p) : 𝓞 K := (d.flat.weave f).choose

include d

private lemma sewn (f : Tuple K p) : Thread p (d.rep f : K) f :=
  (d.flat.weave f).choose_spec.1

private lemma off : Away H.F.bad (matP K p) :=
  fun _ m ↦ D.zero_off (p_nn p) (fun n ↦ Finset.disjoint_left.mp d.disj m (by rwa [p_bad] at n))

omit d in
private lemma denom (x : 𝓞 K) : (x : K)/p ∈ D.lat (-matP K p) := by
  let n : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  rcases eq_or_ne (x : K) 0 with z|nz
  · rw [z,zero_div]; apply zero_mem
  rw [lat_iff (div_ne_zero nz n),divisor_div nz n,matP]
  rw [le_sub_iff_add_le,neg_add_cancel]
  exact divisor_int x

private lemma sep {f g : Tuple K p}
    (h : (d.rep f : K)/p - (d.rep g : K)/p ∈ H.pad.lat) : f = g := by
  have k : (p : K) ∈ D.lat (matP K p) :=
    (lat_iff (Nat.cast_ne_zero.mpr p.prop.ne_zero)).mpr le_rfl
  have v := D.mul_lat h k
  rw [← sub_div,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)] at v
  apply (d.sewn f).separate (d.sewn g)
  intro a
  simpa [d.flat.p_post,d.away _ (show post p a ∈ above K p by simp)] using V.lat.mp v (post p a)

private lemma old_paint (y : K) (x : 𝓞 K) :
    H.paint (H.pad - matP K p) (y + x/p) = H.paint H.pad y := by
  rw [H.paint_shift _ d.off,d.hush,glow_zero,one_mul]
  apply H.paint_close
  intro v m
  rw [add_sub_cancel_left,← Finsupp.add_apply, H.pad_add]
  apply (V.lat.mp (denom (p := p) x) v).mono
  rw [Finsupp.neg_apply,Finsupp.neg_apply,neg_le_neg_iff,d.off v m]
  exact different_nn v

variable [IsTotallyComplex K] (χ : DirichletCharacter ℂ p) (ne : χ ≠ 1)

private lemma dyed_paint {y : K} (hy : y ∈ H.pad.lat) (f : Tuple K p) :
    (d.flat.dye χ ne).paint (H.pad - matP K p) (y + (d.rep f : K)/p) =
      χ (lacquer p H.cond) * (∏ a, χ (f a)) := by
  have off : Away (d.flat.dye χ ne).F.bad (-H.pad) := by
    change Away (matP K p).bad _
    rw [p_bad]; exact d.away.neg
  have e := (d.flat.dye χ ne).paint_period (J := H.pad - matP K p)
    (x := y + (d.rep f : K)/p) (y := (d.rep f : K)/p) (by
      rw [add_sub_cancel_right,show (d.flat.dye χ ne).F = matP K p from rfl,sub_add_cancel]; exact hy)
  rw [e,show H.pad - matP K p = -matP K p - -H.pad by abel, paint_shift _ _ off,
    d.flat.dye_paint χ ne (d.sewn f),
    show (d.flat.dye χ ne).χ = hueTwist χ from rfl, glow_hue, D.norm_neg,H.norm_pad,inv_inv]

def jacket (d : Dry H p) (χ : DirichletCharacter ℂ p) (ne : χ ≠ 1) :=
  H.combine (d.flat.dye χ ne) (show Disjoint _ (matP K p).bad from by rw [p_bad]; exact d.disj)

lemma jacket_F : (d.jacket χ ne).F = H.F + matP K p := rfl

lemma jacket_pad : (d.jacket χ ne).pad = H.pad - matP K p := by
  rw [pad,jacket_F,pad]; abel

lemma jacket_cond : (d.jacket χ ne).cond = H.cond * (p:ℚ)^deg K := by
  rw [cond,jacket_F,D.norm_add,p_norm,cond,mul_assoc]

private lemma sample {y : K} (hy : y ∈ H.pad.lat) (f : Tuple K p) :
    let z := y + (d.rep f : K)/p
    (d.jacket χ ne).paint (d.jacket χ ne).pad z * buzz z =
      (H.paint H.pad y * buzz y) * χ (lacquer p H.cond) *
        ∏ a, (χ (f a) * ZMod.stdAddChar (f a)) := by
  dsimp only
  rw [jacket_pad,jacket,combine_paint,d.old_paint, d.dyed_paint χ ne hy,
    buzz_add,(d.sewn f).buzz,Finset.prod_mul_distrib]
  ring

lemma jacket_gauss :
    (d.jacket χ ne).gauss = H.gauss * χ (lacquer p H.cond) * budSum χ ^ deg K := by
  rw [(d.jacket χ ne).gauss_sum (fun z : Fin H.F.size × Tuple K p ↦
    H.pad.rep H.nn z.1 + (d.rep z.2:K)/p)]
  · rw [Fintype.sum_prod_type]
    simp_rw [fun i ↦ d.sample χ ne (H.pad.rep_mem H.nn i), ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul,
      ← Fintype.prod_sum (fun (_ : Emb K) x ↦ χ x * ZMod.stdAddChar x),
      Finset.prod_const,Finset.card_univ,Emb.card]
    rfl
  · rw [Fintype.card_prod,Fintype.card_fin,jacket_F,D.size_add H.nn (p_nn p)]
    have sz := D.cast_size (p_nn (K := K) p)
    rw [p_norm] at sz
    rw [Fintype.card_fun,ZMod.card,Emb.card,← deg]
    congr 1
    exact_mod_cast sz.symm
  · intro z
    rw [jacket_pad]
    have ng : H.pad ≤ 0 := sub_nonpos.mpr ((neg_nonpos.mpr different_nn).trans H.nn)
    exact add_mem ((D.lat_le.mpr (sub_le_self _ (p_nn p))) (H.pad.rep_mem H.nn z.1))
      ((D.lat_le.mpr (by simpa using sub_le_sub_left ng (matP K p))) (denom _))
  · rintro ⟨i,f⟩ ⟨j,g⟩ e
    dsimp only at e
    rw [add_sub_add_comm] at e
    obtain rfl : f = g := d.sep ((add_mem_cancel_left
      (sub_mem (H.pad.rep_mem H.nn i) (H.pad.rep_mem H.nn j))).mp
      ((D.lat_le.mpr (sub_le_self _ H.nn)) e))
    rw [sub_self,add_zero,← H.pad_add] at e
    exact Prod.ext (H.pad.rep_sep _ e) rfl

open Paint

private lemma atom_val (v : V K) :
    val (d.jacket χ ne).F.bad (d.jacket χ ne).χ v.atom =
      χ v.q * val H.F.bad H.χ v.atom := by
  rw [val_atom,val_atom,jacket_F,D.bad_add H.nn (p_nn p),p_bad]
  simp only [Finset.mem_union,mem_above]
  by_cases m : v ∈ H.F.bad
  · simp [m]
  simp only [m, false_or, ite_false]
  split
  next e =>
    rw [v.q_eq,e,Nat.cast_pow,ZMod.natCast_self,zero_pow v.f_pos.ne',
      MulChar.map_nonunit _ not_isUnit_zero,zero_mul]
  next e =>
    have nz : (v.q : ZMod p) ≠ 0 := by
      rw [v.q_eq,Nat.cast_pow]
      exact pow_ne_zero _ (mt (CharP.cast_eq_zero_iff _ p.val _).mp
        (fun h ↦ e (Subtype.ext (((Nat.dvd_prime v.p.prop).mp h).resolve_left p.prop.ne_one).symm)))
    rw [show (d.jacket χ ne).χ = H.χ + hueTwist χ from rfl,
      AddMonoidHom.add_apply,glow_add,glow_hue,D.norm_atom,lacquer_nat nz,mul_comm]

private lemma jacket_leaf (v : V K) :
    leaf (d.jacket χ ne).F.bad (d.jacket χ ne).χ v =
      (leaf H.F.bad H.χ v).twisted (scarf χ) := by
  unfold Leaf.twisted
  simp [leaf,Leaf.n,v.q_eq,d.atom_val,scarf_apply]

lemma jacket_echo :
    (d.jacket χ ne).echo = Echo.twist (scarf χ) H.echo := by
  ext q
  simp only [Hecke.echo,echo_apply,d.jacket_leaf,Leaf.echo_twisted,Echo.twist_apply,Finset.mul_sum]

lemma jacket_root (n : ℕ) (e : deg K = 2*n) :
    (d.jacket χ ne).root =
      H.root * χ (lacquer p H.cond) * (budSum χ ^ 2 / p)^n := by
  rw [root,d.jacket_gauss,jacket_F,D.norm_add,p_norm,e,root,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,mul_comm 2 n,pow_mul (p:ℝ),
    Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (by positivity)]
  push_cast
  rw [mul_comm n 2,pow_mul,div_pow]
  ring
