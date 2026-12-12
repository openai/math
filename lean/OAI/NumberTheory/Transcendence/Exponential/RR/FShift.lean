module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FPivot
public import OAI.NumberTheory.Transcendence.Exponential.RR.FHeight

/-!
# Engine shift

Combines disk sheets, translated solution, and uniform bounds.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker

open PowerSeries
attribute [local instance] radiusPos

variable {k : Type} [Field k] {l : Line k} {a b : Point k l.R}
  {p : ℕ} [Fact p.Prime] {v : k →+* ℂ_[p]}
  {D I α : Type} {ω : α → Ω[l.R⁄k]}
  {ε B h P : ℝ}

namespace Disk

lemma flip [Cover.DiskKit] [CharZero k] (disk : Disk ω a b v) : Disk ω b a v where
  integral := by
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le disk.near.le disk.integral)
  close := by rw [map_sub]; exact disk.near
  ordinary z hz := disk.ordinary z (by
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt hz disk.near))
  forms := disk.forms_b

variable [Algebra k qbar] {Y : FinEt k l.R} {H : Type}

abbrev slot (ea : D ≃ Sheet Y a) (u : Sol v qbar) (f : H → (cover Y)) :=
  (slots (T := Tower.line Y) ea f).map (PowerSeries.map u.toRingHom)

lemma slot_apply (ea : D ≃ Sheet Y a) (u : Sol v qbar) (f : H → (cover Y)) (i j) :
    slot ea u f i j = (cover Y).taylor (atFiber u (ea i)).val (f j) :=
  map_slots (T := Tower.line Y) ea u f i j

variable [Fintype D]
  [NumberField k] [CurveTopo] [CurveConn] [Cover.DiskKit]
  {ea : D ≃ Sheet Y a} {eb : D ≃ Sheet Y b}
  {u : Sol v qbar} {m : Equiv.Perm D}

lemma tate_slot (disk : Disk ω a b v) (hε : 0 < ε)
    (hd : ‖v (a l.t - b l.t)‖ ≤ exp (-ε))
    (gal : GaloisCover Y a) (hp : ¬ p ∣ Fintype.card D)
    (hm : Matching ea eb u m)
    (f : H → (cover Y)) {x y cost}
    (hf : ∀ i, K.Controlled (cover Y) x y B cost (f i)) :
    ∃ W : Matrix D H (Tate ℂ_[p] (exp (-ε))), MatSmall B W ∧
      slot eb u f = W.map Tate.forget ∧
      slot ea u f = basisMap _ m * W.map (pivot hd) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr ea, ← deg_cover] at hp
  have eu : u.toRingHom (algebraMap k qbar (b l.t)) = v (b l.t) := u.commutes _
  have ec : u.toRingHom.comp (algebraMap k qbar) = v := RingHom.ext u.commutes
  have bound (i j n) : ‖coeff n (slot eb u f i j)‖ ≤ exp B := by
    rw [slot, map_apply, coeff_map]
    exact (hf j).uniform u.toRingHom gal.rich hp (b l.t)
      (eu.symm ▸ disk.flip.integral) (by rw [eu,ec]; exact disk.flip.ordinary)
      ((Tower.line Y).atSheet (eb i)) n
  choose w hw hb using fun i j => tate_uniform hε (bound i j)
  refine ⟨of w, hb, (Matrix.ext hw).symm, ?_⟩
  ext i j : 1
  obtain ⟨i,rfl⟩ := m.surjective i
  rw [basisMap_mul_apply m.injective, map_apply, of_apply, slot_apply]
  exact (pivot_match hd (_root_.map_sub ..) (hm i) ((hw i j).trans (slot_apply ..))).symm

end Disk

private lemma kro_bound {K : Type} [SeminormedRing K] {m n m' n' : Type}
    {A : Matrix m n K} {A' : Matrix m' n' K}
    {b b' : ℝ} (h : MatSmall b A) (h' : MatSmall b' A') (le : b+b' ≤ P) :
    MatSmall P (A ⊗ₖ A') := by
  rintro ⟨i,i'⟩ ⟨j,j'⟩
  refine (norm_mul_le (A i j) (A' i' j')).trans ?_
  apply le_trans _ (Real.exp_le_exp.mpr le)
  rw [Real.exp_add]
  exact mul_le_mul (h i j) (h' i' j') (norm_nonneg _) (Real.exp_pos _).le

variable [Fintype D] [Fintype I]

private lemma kro_shift {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    {δ : K} (hd : ‖δ‖ ≤ exp (-ε))
    (m : Equiv.Perm D) (T : Coord I I K)
    {H : Type} (Fa Fb : S.Port (D × I) (H × I) K)
    (W Z : Matrix D H (Tate K (exp (-ε))))
    (G : Coord I I (Tate K (exp (-ε))))
    (Ga Gb : Coord I I (PowerSeries K))
    (wb : Fb.a = W.map Tate.forget ⊗ₖ Gb.inv)
    (zb : Fb.b = (Z.map Tate.forget)ᵀ ⊗ₖ Gb.mat)
    (gb : G.map Tate.forget = Gb)
    (wa : Fa.a = (basisMap _ m * W.map (pivot hd)) ⊗ₖ Ga.inv)
    (za : Fa.b = (basisMap _ m * Z.map (pivot hd))ᵀ ⊗ₖ Ga.mat)
    (ga : Ga = (G.map (pivot hd)).comp (T.symm.map C))
    (hw : MatSmall B W) (hz : MatSmall B Z) (hg : G.Small h) (fit : B+h ≤ P)
    (ht : T.Small P) (hδ : ‖δ‖ ≤ exp (-100*ε)) :
    S.Shift P ε δ Fa Fb ((Coord.perm _ m).kronecker T) := by
  have z : MatSmall B (Zᵀ) := fun i j => hz j i
  refine ⟨hδ, by simpa using (Coord.perm_small m).kronecker ht, hd,
    W ⊗ₖ G.inv, Zᵀ ⊗ₖ G.mat, kro_bound hw hg.2 fit, kro_bound z hg.1 fit,
    ?_, ?_, ?_, ?_⟩
  · rw [wb, map_kronecker, ← gb]; rfl
  · rw [zb, map_kronecker, ← gb]; rfl
  · change Fa.a = (basisMap _ m ⊗ₖ T.mat).map C *
      (W ⊗ₖ G.inv).map (pivot hd)
    rw [wa, map_kronecker, map_kronecker, basisMap_map, ← mul_kronecker_mul, ga]
    rfl
  · change Fa.b = (Zᵀ ⊗ₖ G.mat).map (pivot hd) *
      (basisMap _ m.symm ⊗ₖ T.inv).map C
    rw [za, transpose_mul, basisMap_transpose,
      map_kronecker, map_kronecker, basisMap_map, ← mul_kronecker_mul, ga]
    rfl

variable [NumberField k] [Algebra k qbar]
  [CurveTopo] [CurveConn] [Cover.DiskKit]
  [DecidableEq I] [Fintype α] {M : α → Matrix I I k} {r : ℕ}
  {Y : FinEt k l.R} {ea : D ≃ Sheet Y a} {eb : D ≃ Sheet Y b}
  {u : Sol v qbar} {m : Equiv.Perm D}

theorem Disk.shift (disk : Disk ω a b v)
    (gal : GaloisCover Y a) (hp : ¬ p ∣ Fintype.card D) (hm : Matching ea eb u m)
    (hε : 0 < ε) (safe : Secure (a l.t - b l.t) ε) (he : 2/ε ≤ h)
    (e : Regime k α B h P) (t : Allowed D M r h)
    {x y : k} (w : K.Packet (cover Y) x y B)
    (T : Coord I I ℂ_[p]) (hT : Carries ω M a b v T.mat) :
    S.Shift P ε (v (a l.t - b l.t))
      ((port (T := Tower.line Y) ω t.stops ea w).map u.toRingHom)
      ((port (T := Tower.line Y) ω t.stops eb w).map u.toRingHom)
      ((Coord.perm _ m).kronecker T) := by
  have : Nonempty D := gal.nonempty.map ea.symm
  have hδ := safe v disk.close
  have hd : ‖v (a l.t - b l.t)‖ ≤ exp (-ε) :=
    hδ.trans (Real.exp_le_exp.mpr (by linarith))
  have fit : B + 2*h^3 ≤ P := by
    apply (add_le_add e.upper le_rfl).trans
    apply le_trans _ e.fourth
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le e.large
    rw [← sub_nonneg]; ring_nf; positivity
  obtain ⟨W,hw,wb,wa⟩ := disk.tate_slot hε hd gal hp hm w.f w.left
  obtain ⟨Z,hz,zb,za⟩ := disk.tate_slot hε hd gal hp hm w.g w.right
  obtain ⟨G,g,hg⟩ := disk.run he hε e.large t.depth (t.letterSize e.degree e.alphabet _) t.stops
  have ht : T.Small P := by
    rw [Coord.ext (Carries.unique t.stops hT (g.carries hd))]
    exact (Run.small_eval hg hd).mono ((le_add_of_nonneg_left e.B0).trans fit)
  refine kro_shift hd _ _ _ _ W Z G _ _ ?_ ?_ g ?_ ?_ (g.moved disk hε hd hT)
    hw hz hg fit ht hδ
  · rw [← wb]; exact map_port_a (T := Tower.line Y) ω t.stops eb w u
  · rw [← zb]; exact map_port_b (T := Tower.line Y) ω t.stops eb w u
  · rw [← wa]; exact map_port_a (T := Tower.line Y) ω t.stops ea w u
  · rw [← za]; exact map_port_b (T := Tower.line Y) ω t.stops ea w u

end OAI.NumberTheory.Transcendence.Exponential.RR.F
