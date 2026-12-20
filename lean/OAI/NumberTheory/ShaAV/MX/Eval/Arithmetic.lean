module

public import OAI.NumberTheory.ShaAV.MX.Eval.PacketBasic
public import OAI.NumberTheory.ShaAV.MX.Eval.Pole
public import OAI.NumberTheory.ShaAV.MX.Path.Kit
public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.Inf.ActGroup

/-!
# Rationality of packets
-/

public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness
open MvPowerSeries hiding X

variable {X : AV} {b : X.ι → ℂ} {l m n : ℕ} {K : Amb}
variable {σ : Type*} {ι κ : Type}

section

variable [X.Standard] {g : AutC}

lemma frame_act (hg : X.Stable g) (hb : ∀ i, g (b i) = b i)
    (l : ℕ) (x : X) :
    frame X b l (X.act g x) = g (frame X b l x) := by
  simp only [frame, dotProduct, hg.normer_act, ← hg.act_nsmul,
    hg.coord_act, map_mul, map_sum, hb]

lemma atom_act (hg : X.Stable g) (a : Atom X l m n) (x : X) :
    atom X l m n a (X.act g x) = g (atom X l m n a x) := by
  simp only [atom, hg.normer_act, ← hg.act_nsmul, hg.coord_act, map_mul, map_prod]

lemma columns_act (hg : X.Stable g) {A : Matrix (Atom X l m n) κ ℂ}
    (hA : ∀ a c, g (A a c) = A a c) (c : κ) (x : X) :
    columns X A c (X.act g x) = g (columns X A c x) := by
  simp only [columns, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_mul, atom_act hg, hA]

lemma frameEval_act (hg : X.Stable g) (hb : ∀ i, g (b i) = b i)
    {f f' : X → ℂ} (hf : ∀ x, f' (X.act g x) = g (f x))
    (l J : ℕ) (t : X.Arc σ) :
    frameEval X b l J (t.act g) f' =
      map (g : ℂ →+* ℂ) (frameEval X b l J t f) := by
  simp only [frameEval, t.act_form hg.toStable hf,
    t.act_form hg.toStable (frame_act hg hb l), map_mul, map_pow, ← series_inverse,
    PV.Inf.map_series_inverse]

lemma frameEval_mem (hX : X.Defined K) (hb : ∀ i, b i ∈ K)
    {f : X → ℂ} (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x))
    (l J : ℕ) {t : X.Arc σ} (ht : t.Rat K) :
    ∀ d, coeff d (frameEval X b l J t f) ∈ K :=
  PV.Inf.coeff_mem_iff_fixed.mpr fun g hg => by
    rw [← frameEval_act (hX hg) (fun i => hg _ (hb i)) (hf g hg), ht.act hg]

end

variable [NNData] [PathKit]

lemma nsmul_packetPoint (X : AV) (l : ℕ) (x : X) :
    (2 ^ l : ℕ) • packetPoint X l x =
      X.lift ((2 ^ l : ℕ) • x) + X.param.arc 0 := by
  rw [packetPoint, smul_add, X.param.nsmul_inc, PV.Inf.lift_nsmul]

variable [NNTheory] [NumberField K] [Finite σ]

lemma packetPoint_rat (hX : X.Defined K) {x : X} (hx : X.Rat K x) (l : ℕ) :
    (packetPoint X l x).Rat K :=
  (PV.Inf.rat_lift hx).add (X.param.adm_inc hX (X.param_defined hX) l).rat hX

lemma pathPoint_rat (hX : X.Defined K) {t : X.Arc σ} (ht : t.Rat K) (l : ℕ) :
    (pathPoint X l t).Rat K :=
  (ht.rename _).add ((X.param.adm_inc hX (X.param_defined hX) l).rat.rename _) hX

variable [X.Standard]

lemma Pole.packet_mem (h : Pole X K b) (hX : X.Defined K)
    {x : X} (hx : X.Rat K x) (a : Atom X l m n) (d : Fin X.g →₀ ℕ) :
    coeff d (packet X b l (m+n) x (atom X l m n a)) ∈ K :=
  frameEval_mem hX h.mem (fun _ hg => atom_act (hX hg) a)
    l (m+n) (packetPoint_rat hX hx l) d

lemma pathPacket_mem (hX : X.Defined K) (hb : ∀ i, b i ∈ K)
    {f : X → ℂ} (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x))
    (l J : ℕ) {t : X.Arc σ} (ht : t.Rat K) (d) (k) :
    coeff k (coeff d (pathPacket X b l J t f)) ∈ K := by
  rw [pathPacket, coeff_coeff_curry]
  exact frameEval_mem hX hb hf _ _ (pathPoint_rat hX ht l) _

lemma Pole.coeff_pathEval_mem (h : Pole X K b) (hX : X.Defined K)
    {g : ι → X} (hg : ∀ i, X.Rat K (g i)) {x : X} (hx : X.Rat K x)
    {t : X.Arc σ} (ht : t.Rat K)
    {A : Matrix (Atom X l m n) κ ℂ} (hA : ∀ a c, A a c ∈ K)
    (N : ℕ) (i c k) :
    coeff k (pathEval X b l (m+n) N g x t (columns X A) i c) ∈ K := by
  rw [pathEval_apply]
  exact pathPacket_mem hX h.mem
    (fun _ hf => columns_act (hX hf) (fun a c => hf _ (hA a c)) c)
    _ _ ((PV.Inf.rat_lift (hX.rat_add (hg i.1) hx)).add ht hX) _ _

end SAV.MX
