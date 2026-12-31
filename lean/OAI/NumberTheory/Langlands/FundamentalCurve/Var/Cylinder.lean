module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Domain

/-!
# Refrigerator: relocate all spectator anchors
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
variable {H' : Type} [CompleteLattice H'] [Ranked H'] [CutOK H']
variable {Q : Parlor g V κ G H'} {β : H'} {e : ι ↪ κ}
variable {G' : N} {f : IsoA (E ⊗ₒ G') G} {cyl : L → H'}
variable {Y : M.Sq ι}

lemma Book.relocate [Nonempty ι] {B : Book g ι m} {b : Book g κ d} {i}
    (h : (B.reindex e).Into b i) :
    ∃ a : Book g ι d, B.Into a i ∧ a.X = b.X ∧ a.aim = b.aim * M.entry e := by
  classical
  let k := Function.invFun e ∘ b.pos
  have l := Function.leftInverse_invFun e.injective
  have sy : M.Split k k b.X :=
    fun _ _ ne => b.split_X _ _ (fun E => ne (congrArg (Function.invFun e) E))
  have sa : M.Split k id (b.aim * M.entry e) := by
    rw [M.mul_entry]
    exact fun i j ne => b.split_aim _ _ (fun E => ne ((congrArg (Function.invFun e) E).trans (l j)))
  obtain ⟨a,ha,_,_,_,ax,aa⟩ := B.expand i b.stack k b.above sy sa
    (by rw [h.X,B.X_reindex])
    (by rw [h.link,B.link_reindex,← M.entryH_mul,M.entry_isometry e.injective,M.mul_eye])
    (fun i => congrArg g.perm (h.adr i))
    (fun i => congrArg (fun x => (g.v x).2) (h.adr i))
    (fun i => (congrArg (Function.invFun e) (h.pos i)).trans (l _))
  exact ⟨a,ha,ax,aa⟩

lemma Rule.unpush (T : Rule m G) (f : IsoA E G) :
    push f.hom (push f.inv T) = T := by
  funext n i
  simp only [push, ← Mor.seq_push, ← wl_seq]; simp

lemma Rule.inf_push (T U : Rule m E) (f : IsoA E G) :
    push f.hom (T ⊓ U) = push f.hom T ⊓ push f.hom U := by
  funext n i
  exact ((IsoA.refl _).tensor f).hom_monic.push_inf .. 

namespace Parlor

variable (P) in
structure Tube (Q : Parlor g V κ G H') (e : ι ↪ κ)
    (f : IsoA (E ⊗ₒ G') G) (cyl : L → H') : Prop where
  scale (α δ : L) : rdist (cyl α) (cyl δ) ≤ rdist α δ * len N G'
  view {m : Machine D.P} (B : Book g ι m) {T} : D.Formula T →
    Q.view (B.reindex e) (Rule.push f.hom (T.amplify ⊤)) = cyl (P.view B T)

lemma Tube.plain (s : P.Tube Q e f cyl) (h : P.Plain α) : Q.Plain (cyl α) := by
  obtain ⟨_,B,T,ht,rfl⟩ := h
  exact ⟨_,_,_,(ht.amplify _).push _, s.view B ht⟩

lemma Tube.seen [MetricSpace L] [RankMetric L] [MetricSpace H'] [RankMetric H']
    (s : P.Tube Q e f cyl) (h : P.Seen α) : Q.Seen (cyl α) := by
  have c : LipschitzWith ⟨_,(len N).nonneg G'⟩ cyl := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_rdist,dist_eq_rdist,mul_comm]; exact s.scale ..
  exact closure_minimal (fun _ p => (s.plain p).seen) (isClosed_closure.preimage c.continuous) h

variable [SurfaceTheorem]

lemma Stroll.above (p : M.PSD Y) (h : P.Stroll Y w α) (B : Book g ι m) :
    ∃ d, ∃ b : Book g ι d, ∃ i, B.Into b i ∧
      ∃ T, D.Formula T ∧ P.view b T = α ∧ b.Walk T Y w := by
  obtain ⟨_,a,T,ht,rfl,t⟩ := h
  obtain ⟨_,b,⟨i,hi⟩,j,hj⟩ := B.joint a
  exact ⟨_,b,i,hi,_,ht.extend _,P.extend hj _, t.extend ht p hj⟩

lemma Tube.move [Nonempty ι] [PriceTheorem]
    (s : P.Tube Q e f cyl) (v : V.Resident) (p : M.PSD Y)
    (pos : 0 < len N G') (h : Q.Stroll (M.sandwich (M.entry e) Y) w β)
    (B : Book g ι m) :
    ∃ α, P.Stroll Y (w / len N G') α ∧ rk β = rk α * len N G' ∧
      ∀ T, D.Formula T → rk (β ⊓ cyl (P.view B T)) =
        rk (α ⊓ P.view B T) * len N G' := by
  obtain ⟨d,b,i,hi,T,ht,rfl,t⟩ := h.above (p.sandwich _) (B.reindex e)
  obtain ⟨a,ha,ax,aa⟩ := Book.relocate hi
  obtain ⟨r⟩ := P.drain v.toRegulated.toAudible a pos
  obtain ⟨U,hu,rfl⟩ : ∃ U, D.Formula U ∧ Rule.push f.hom U = T :=
    ⟨_,ht.push f.inv, Rule.unpush T f⟩
  have rnk {Z} (hz : D.Formula Z) :
      rk (Q.view b (Rule.push f.hom Z)) = rk (r.view Z) * len N G' := by
    rw [Q.rk_view b (hz.push _),r.rank hz,ax,b.legal.mass_push_iso hz]
  refine ⟨_, Stroll.drain p r hu ?_, rnk hu, ?_⟩
  · rw [div_mul_cancel₀ _ pos.ne',Book.Walk,aa,ax, ← M.sandwich_sandwich]
    unfold Book.Walk Pace at t
    unfold Pace
    filter_upwards [t,self_mem_nhdsWithin] with z h (hz : 0 < z)
    rwa [b.legal.mass_push_iso hu,
      (b.legal.move ((p.sandwich _).sandwich _) hz.le).mass_push_iso hu] at h
  · intro T ht'
    rw [← s.view B ht',← Q.extend hi,← P.extend ha,← r.amp (ht'.extend i),
      ← r.inf hu ((ht'.extend i).amplify _), ← Q.inf]
    rw [← rnk (hu.inf ((ht'.extend i).amplify _)), Rule.inf_push]
    rfl

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
