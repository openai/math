module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Pitch
public import OAI.NumberTheory.RankCircuits.W.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open NumberField Filter Spectrum
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene} {α β : Type}
variable {p : Nat.Primes}

variable {P : Setup K S} {I J : Type}

namespace Fieldwork


lemma patch_norm (M : Model S (Cp p)) (F : Frame S) (x : M.A)
    (loc : ∀ r > (0:ℝ), ∃ b : Band, r ∈ b ∧ ‖M.act.e F (F.slab b) x‖ < 1)
    (b : Band) : ‖M.act.e F (F.slab b) x‖ < 1 := by
  let good := {b : Band // ‖M.act.e F (F.slab b) x‖ < 1}
  have cover : Set.Icc b.a b.b ⊆ ⋃ b : good, b.val.region := by
    intro r hr
    obtain ⟨j,hj,h⟩ := loc r (b.pos.trans_le hr.1)
    exact Set.mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩
  obtain ⟨δ,pos,g⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun _ => isOpen_Ioo) cover
  refine M.act.mesh F (F.slab_cell b) ⟨b.a,b.b,subset_rfl⟩ x (half_pos pos)
    (fun y => ‖y‖ < 1) (by simp) (fun _ _ i j =>
      (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt i j)) ?_
  rintro V cell sub ⟨q,qm⟩ c hc
  obtain ⟨⟨j,hj⟩,t⟩ := g q.fst ⟨(sub qm).1.le, (sub qm).2.le⟩
  have inc : V ⊆ F.slab j := fun r m => t
    ((dist_triangle_right r.fst q.fst c).trans_lt
      ((add_lt_add (hc _ m) (hc _ qm)).trans_le (by linarith)))
  have lim := (M.contraction F cell _).trans_lt hj
  rwa [M.act.inter F cell (F.slab_cell j), Set.inter_eq_left.mpr inc] at lim

def Distinct (f : J → α → 𝓞 K) (p : Nat.Primes) :=
  ∀ v : FinEmb K p, ∀ x y, (∀ j, ‖v (f j x) - v (f j y)‖ < 1) → x = y

lemma distinct_cofinite [Finite α] {f : J → α → 𝓞 K} (h : Separates f) :
    ∀ᶠ p in cofinite, Distinct f p := by
  have aux (x y : α) :
      ∀ᶠ p in cofinite, ∀ v : FinEmb K p, (∀ j, ‖v (f j x) - v (f j y)‖ < 1) → x = y := by
    by_cases e : x = y
    · simp [e]
    have : ∃ j, (f j x : K) ≠ f j y := by
      by_contra! g
      exact e (h (funext (fun j => Subtype.ext (g j))))
    obtain ⟨j,ne⟩ := this
    filter_upwards [(cofinite_finPlace _).mp ((cofinite_place _).mp
      (cofinite_abs_eq_one (sub_ne_zero.mpr ne)))] with p hp v lim
    have z : ‖v ((f j x : K) - f j y)‖ = 1 := hp v
    exact False.elim ((lim j).ne (by simpa using z))
  filter_upwards [eventually_all.mpr fun x => eventually_all.mpr (aux x)] with p g
  exact fun v x y => g x y v

lemma Distinct.hue {f : J → α → 𝓞 K} (h : Distinct f p) (σ : Gal(K/ℚ)) :
    Distinct (fun j => hue σ ∘ f j) p :=
  fun v => h (v.comp σ.toAlgHom.toRingHom)

variable [PrismAPI] [IsGalois ℚ K]

lemma small_patch {x : Desk P α} {b : Band} {f : α → 𝓞 K}
    (tag : x.Tag b f) (u : Unram K p) (v : FinEmb K p) (F : Frame S)
    (j : ℤ) (fix : frobeniusAt v ^ j = 1)
    (r : ℝ) (h : (p.val:ℝ)^j * r ∈ b) :
    let w := x.world ⟨p,v⟩
    ∃ c : Band, r ∈ c ∧
      ‖w.M.act.e F (F.slab c) (w.x.val (fun i => v (f i)))‖ < 1 := by
  intro w
  obtain ⟨a,inc,m⟩ := Band.exists_inside h
  have pos := Model.scale_pos p j
  let c := a.scale (((p.val:ℝ)^j)⁻¹)
  have cancel : c.scale ((p.val:ℝ)^j) = a := by
    rw [← Band.scale_mul a pos (inv_pos.mpr pos), mul_inv_cancel₀ pos.ne', Band.scale_one]
  refine ⟨c,(c.mul_mem_scale pos r).mp (by rwa [cancel]), ?_⟩
  refine (Shadow.norm_tag (v := v) u w F (F.slab_cell c) j 1 1 f ?_).trans_lt
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by simpa using Shadow.toll_pos p j)))
  rw [dilate F _ pos,cancel,fix,mul_one]
  exact tag ⟨p,v⟩ F a inc

open Real

lemma extinct [Probing P] [WAPI] {x : Desk P α} {f : J → α → 𝓞 K}
    {d : Pitch} {t : I → ℝ} (tag : ∀ i j, x.Tag (d.tube (t i)) (f j))
    (u : Unram K p) (sep : Distinct f p)
    (cover : ∀ z : ℝ, ∃ (i : I) (k : ℤ),
      z + k*((Nat.card Gal(K/ℚ):ℝ) * PNT.logp p) ∈ Set.Ioo (t i) (t i+d.δ)) :
    x.e = 0 := by
  let v : FinEmb K p := Classical.ofNonempty
  let w := x.world ⟨p,v⟩
  let F : Frame S := Classical.ofNonempty
  have := x.finite
  refine Probing.quiet x ⟨p,v⟩ ?_
  refine World.Rules.quiet_mod (w := w) (Probing.single x ⟨p,v⟩).forward
    (fun j a => v (f j a)) (fun _ _ => finEmb_norm_le_one ..) F ?_ id (sep v)
  intro j b
  rw [World.N,Model.Symbol.eval,Model.Symbol.eval]
  apply patch_norm
  intro r pos
  obtain ⟨i,k,h⟩ := cover (log r)
  let l := (Nat.card Gal(K/ℚ):ℤ) * k
  apply small_patch (tag i j) u v F l
  · simp [l,zpow_mul]
  · change exp (t i) < _ ∧ _ < exp (t i+d.δ)
    have pp := Model.scale_pos p l
    rw [← lt_log_iff_exp_lt (mul_pos pp pos),← log_lt_iff_lt_exp (mul_pos pp pos),
      log_mul pp.ne' pos.ne',log_zpow]
    rw [show (l:ℝ)*log p.val + log r = log r + k*((Nat.card Gal(K/ℚ):ℝ) * PNT.logp p) by
      dsimp [l,PNT.logp]; push_cast; ring]
    exact h

end Fieldwork

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
