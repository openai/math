/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Draft

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {S A : NSA.Obj.{0}} [HIdx S]


variable {m : ℕˢ} {x : HP S (HFin m)} {k : S ⟶ᵢ fixed ℤ}

private lemma back_stop (x : HP S (HFin m))
    {n : ℕˢ} (hb : ∀ i, 0 ≤ k i ∧ k i ≤ n) :
    Fits (zMask (icomp (toggle (lastRows m n)) (hpGet x)) * hpShift x k)
      (drive • hpNode x) (drive • hpNode x + drive • k) := by
  have h : HFinite S := inferInstance
  standardize with h hb
  intro i j nz
  simp at nz
  obtain ⟨hi,nz⟩ := nz
  rw [x.vary_of_fiber _ (x.fiber_of_vary_ne _ nz),shiftM_apply] at nz
  specialize hb i
  let a : Fin m := ⟨((x.get i : ℤ) + k i).toNat, by omega⟩
  have e : (a : ℤ) = x.get i + k i := Int.toNat_of_nonneg (by omega)
  rw [← e,cardPoly_nat] at nz
  have eq : a = x.get j := by simpa using nz
  simp only [Pi.add_apply, Pi.smul_apply, ← eq, e, smul_add]


namespace Board
variable {b : Board S V} {d : Dial S V} {n : ℕˢ}

/-- A short forward step slides the nodes up to rank-dust at the edge. -/
lemma Tuned.draft_short (hd : b.Tuned d) (hG : G.Mod (Q 1000000))
    (hk : Ready x k) (hb : ∀ i, 0 ≤ k i ∧ k i ≤ n) (hn : (n:ℝˢ) ≺ₐ[Q 1000000] m) :
    Draft (b.shift x k)
      (d (drive • hpNode x))
      (d (drive • hpNode x + drive • k)) := by
  have hp : 0 < m := by exact_mod_cast (show (0:ℝˢ) < m by trop only [hn])
  have : Nonempty (HFin m) := by standardize with hp; exact ⟨⟨0,hp⟩⟩
  have := hk.vol.test
  let c := lastRows m n
  have hc := (hd.toFueled.focus x).toCovers
  have h0 : Dust ((b.focus x).mask c) 0 := by
    apply Dust.of_small hG (hc.rank_mask (by trop only [hG,hk.vol.log_small]) c)
    rw [density_lastRows (by exact_mod_cast (show (n:ℝˢ) ≤ m by trop only [hn]))]
    trop only [hn]
  have h1 := h0.add (Dust.refl ((b.focus x).mask (toggle c)))
  rw [hc.mask_add_toggle,zero_add,b.focus_mask] at h1
  let P := zMask (icomp (toggle c) (hpGet x))
  have pm : LoadsMat P := .mask _
  have dE := h1.mul_right (b.seat (hpShift x k))
  change Dust _ (b.seat P * _) at dE
  rw [one_mul,← hd.mul pm hk.matrix] at dE
  rw [Draft,Iso.hom_mul,Iso.hom_mul,hd.toFueled.shift_seat hk]
  refine ((dE.mul_right _).trans (.of_eq ?_)).trans (dE.symm.mul_left _)
  exact hd.fits (pm.mul hk.matrix) hk.node_raw (hk.node_raw.add hk.loads.driven) (back_stop x hb)
