module

public import OAI.NumberTheory.Langlands.Law.Optim.Actor
import OAI.NumberTheory.Langlands.SeedTransport
import OAI.NumberTheory.Langlands.UFrame.RankedFlat
import OAI.NumberTheory.Langlands.Mixing

/-! # Domination against independent coefficients -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Optim

open Filter
open scoped Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}

private theorem outer {w : I × J → ℝ} {a : ℝ} {b : I → ℝ}
    (h : Tendsto w (U.prod V).f (𝓝 a))
    (k : ∀ i, Tendsto (fun j => w (i,j)) V.f (𝓝 (b i))) :
    Tendsto b U.f (𝓝 a) := by
  intro s hs
  obtain ⟨t,ht,ct,ts⟩ := exists_mem_nhds_isClosed_subset hs
  have f : ∀ᶠ i in U.f, ∀ᶠ j in V.f, w (i,j) ∈ t :=
    (U.eventually_prod).mp (h.eventually ht)
  exact f.mono fun i hi => ts (ct.mem_of_tendsto (k i) hi)

variable [Serre.Available.{0}]
  {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {n : ℕ}

private theorem independent (q : Raw (U.ranked fun _ => A) (Fin n))
    (x : Fmt (Step V A) (Fin n)) :
    Tendsto (fun i => x.value ((q.val i).map (V.rankedDiag A))) U.f
      (𝓝 ((x.map ((U.prodSnd V).ranked _)).value
        (q.top.map ((U.prodFst V).ranked _)))) := by
  obtain ⟨y,⟨e⟩⟩ := Raw.exists_iso x
  rw [Fmt.value_iso (e.map _) (.refl _),← y.reindex_top,← q.reindex_top]
  apply outer ((y.reindex _).rk_pair (q.reindex _))
  intro i
  rw [Fmt.value_iso e (.refl _)]
  exact y.rk_pair (.const V (q.val i))

theorem across {L : TLaw C A} {Z : AF C (Step U A)} {Y : AF C (Step V A)}
    (h : Descends L Z) (g : descProj Y ≤ L)
    (p : Fmt C (Fin n)) (q : Fmt (Step U A) (Fin n)) :
    ((p.map Y).map ((U.prodSnd V).ranked _)).value
        (q.map ((U.prodFst V).ranked _)) ≤ (p.map Z).value q := by
  obtain ⟨q',⟨e⟩⟩ := Raw.exists_iso q
  rw [Fmt.value_iso (.refl _) (e.map _),Fmt.value_iso (.refl _) e]
  exact le_of_tendsto_of_tendsto' (independent q' _) (h p q')
    (fun i => g ⟨_,p,q'.val i⟩)

end OAI.NumberTheory.Langlands.Law.Optim

/-! ## Uniform bound on staircases of actors -/

namespace OAI.NumberTheory.Langlands.Law.Optim

open scoped Ac

variable [Serre.Available.{0}]
variable {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {I J : Type} {U : UFrame I} {V : UFrame J} {n m : ℕ}

/-- High below (and on) the diagonal, low above. -/
structure Stairs (M N : AF C A) (p : Fmt (Edge C) (Fin n)) (l h s : ℝ)
    (x : Fin m → AF (Edge C) (Step U A)) (y : Fin m → Fmt (Step U A) (Fin n)) : Prop where
  actor i : Actor M N (x i)
  size j : (y j).size ≤ s
  low i j : i < j → val p (x i) (y j) ≤ l
  high i j : j ≤ i → h ≤ val p (x i) (y j)

def HasStairs (M N : AF C A) (p : Fmt (Edge C) (Fin n)) (l h s : ℝ) (m : ℕ) :=
  ∃ (I : Type) (U : UFrame I) (x : Fin m → AF (Edge C) (Step U A)) (y : Fin m → _),
    Stairs M N p l h s x y

variable {M N : AF C A} {p : Fmt (Edge C) (Fin n)} {l h s : ℝ}
variable {x : Fin m → AF (Edge C) (Step U A)} {y : Fin m → Fmt (Step U A) (Fin n)}

theorem Stairs.up (t : Stairs M N p l h s x y) (r : V.Reindex U) :
    Stairs M N p l h s (fun i => (x i).seq (r.ranked _)) (fun j => (y j).map (r.ranked _)) where
  actor i := (t.actor i).reindex r
  size j := by rw [size_reindex]; exact t.size j
  low i j := by rw [val_reindex]; exact t.low i j
  high i j := by rw [val_reindex]; exact t.high i j

theorem Stairs.next (t : Stairs M N p l h s x y)
    {Z : AF (Edge C) (Step U A)} (a : Actor M N Z)
    {q : Fmt (Step U A) (Fin n)} (b : q.size ≤ s)
    (e : h ≤ val p Z q) (f : ∀ i, val p (x i) q ≤ l) (g : ∀ j, h ≤ val p Z (y j)) :
    HasStairs M N p l h s (m+1) := by
  refine ⟨_,U,Fin.snoc x Z,Fin.snoc y q,?_,?_,?_,?_⟩
  · exact Fin.lastCases (by simpa using a) (by simpa using t.actor)
  · exact Fin.lastCases (by simpa using b) (by simpa using t.size)
  · intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [f]
    · exact fun hi => False.elim ((Fin.le_last _).not_gt hi)
    · exact t.low _ _
  · intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [g,e]
    exact t.high _ _

private def mass (M N : AF C A) {z : Edge C} (w : Gate.Station z) :=
  len A (M w.l) + len A (N w.r)

private theorem weight {z : Edge C} (w : Gate.Station z) {Z : AF (Edge C) (Step U A)}
    (a : Actor M N Z) : len _ (Z z) = mass M N w := by
  rw [(len _).iso (w.read Z),Length.bip]
  change len _ ((run Z).left _) + len _ ((run Z).right _) = _
  rw [← observe_mass _ (U.rankedDiagT A), ← observe_mass _ (U.rankedDiagT A)]
  have k := a.back
  rw [show observe _ _ = own M from k.left,show observe _ _ = own N from k.right,
    own_mass,own_mass,mass]

theorem no_tall [QLinear A] [AllLengths A] [LadderAPI]
    (hs : HasSeed A) (d : l < h) (g : ∀ m, HasStairs M N p l h s m) : False := by
  obtain ⟨u⟩ := Gate.station p.src
  obtain ⟨v⟩ := Gate.station p.tgt
  let b := max (max (mass M N u + mass M N v) s) 1
  have bp : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  obtain ⟨B,t⟩ := hs
  obtain ⟨m,k⟩ := LadderAPI.bound B (Fin n)
    (div_pos (sub_pos.mpr d) (mul_pos bp bp))
  obtain ⟨_,V,x,y,w⟩ := g m
  have sx (i : Fin m) : (p.map (x i)).size ≤ b := by
    change len _ (x i p.src) + len _ (x i p.tgt) ≤ _
    rw [weight u (w.actor i),weight v (w.actor i)]
    exact (le_max_left ..).trans (le_max_left ..)
  have sy (j : Fin m) := (w.size j).trans
    ((le_max_right ..).trans (le_max_left ..) : s ≤ b)
  choose P plen pe using fun i => Fmt.pad _ b bp (sx i)
  choose Q qlen qe using fun j => Fmt.pad _ b bp (sy j)
  apply k (t.transport (V.rankedDiag_scales A) zero_lt_one) P Q
  intro i j r hij hjr
  simp only [Probe.value, plen, qlen, (pe _ _).1, (qe _ _).2, ← add_div]
  apply div_le_div_of_nonneg_right _ (mul_pos bp bp).le
  change val p _ _ + _ ≤ val p _ _
  linarith only [w.low i j hij,w.high r j hjr.le]

end OAI.NumberTheory.Langlands.Law.Optim

/-! ## Extension to a dominating actor -/

namespace OAI.NumberTheory.Langlands.Law.Optim

open scoped Ac

variable [Serre.Available.{0}]
variable {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {I J : Type} {U : UFrame I} {V : UFrame J} {M N : AF C A}

/-- Master at the previous stage. -/
abbrev Commands (M N : AF C A) (Y : AF (Edge C) (Step V A)) (r : V.Reindex U) :=
  Master (send U M) (send U N) Y (r.rankedT (fun _ => A))

theorem Commands.high {Y : AF (Edge C) (Step V A)} {r : V.Reindex U} (h : Commands M N Y r)
    {Z : AF (Edge C) (Step U A)} (k : Actor M N Z)
    {n : ℕ} (p : Fmt (Edge C) (Fin n)) (q : Fmt (Step U A) (Fin n)) :
    val p Z q ≤ val p Y (q.map (r.ranked _)) :=
  Master.max h k.home ⟨n,p,q⟩

theorem commanding [ClassicAPI] [QLinear A] [AllLengths A]
    (hs : HasSeed A) (M N : AF C A) (U : UFrame I) :
    ∃ (J : Type) (V : UFrame J) (r : V.Reindex U) (Y : AF (Edge C) (Step V A)),
      Actor M N Y ∧ Commands M N Y r := by
  obtain ⟨_,W,_,t,w,c⟩ := ClassicAPI.optimize (hs.step U) (send U M) (send U N)
  let j := W.rankedFlatT (fun _ => U) (fun _ _ => A)
  have b : j.toAF.Scales 1 := W.rankedFlat_scales _ _
  refine ⟨_,_,W.bindSndConst U,(track t).seq j.toAF,?_,?_⟩
  · unfold Actor send
    rw [← (W.bindSndConst U).rankedDiag_seq,← W.rankedDiag_seq_flat]
    exact Voice.post (actor t w) j b
  · refine c.master.transfer ((W.bindSndConst U).ranked_scales _) ?_
    rw [← W.rankedDiagT_seq_flat]
    exact observe_post _ _ b

end OAI.NumberTheory.Langlands.Law.Optim

/-!
## The ladder argument

Upgrade a descended master to new coefficients. Any higher rank, even on
a new coefficient, is impossible: independent copies of that coefficient
give columns of a staircase. At each extension, earlier actors must have
low value on the new column (domination by the original master, and
descent); the next actor can achieve high value on all columns so far by
the classic optimum theorem.
-/

namespace OAI.NumberTheory.Langlands.Law.Optim

variable [Serre.Available.{0}]
  {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [QLinear A] [AllLengths A] [ClassicAPI] (hs : HasSeed A)
  {M N : AF C A} {I : Type} {U : UFrame I} {n : ℕ}

include hs

private theorem grow {p : Fmt (Edge C) (Fin n)} {l h s : ℝ} {m : ℕ}
    {x : Fin m → AF (Edge C) (Step U A)} {y : Fin m → Fmt (Step U A) (Fin n)}
    (t : Stairs M N p l h s x y) {Y : AF (Edge C) (Step U A)} (k : Actor M N Y)
    (q : Fmt (Step U A) (Fin n)) (b : q.size ≤ s)
    (kq : h ≤ val p Y q) (g : ∀ i, val p (x i) q ≤ l) :
    HasStairs M N p l h s (m+1) := by
  obtain ⟨_,_,r,_,a,w⟩ := commanding hs M N U
  refine (t.up r).next a ((size_reindex r q).le.trans b)
    (kq.trans (w.high k _ _)) (fun i => ?_) (fun j => ?_)
  · rw [val_reindex]
    exact g i
  · exact (t.high j j le_rfl).trans (w.high (t.actor j) _ _)

variable [LadderAPI] {Z : AF (Edge C) (Step U A)}

private theorem high (z : Crown M N Z) {Y : AF (Edge C) (Step U A)} (k : Actor M N Y)
    (p : Fmt (Edge C) (Fin n)) (q : Fmt (Step U A) (Fin n)) :
    val p Y q ≤ val p Z q := by
  by_contra! d
  suffices g : ∀ m, HasStairs M N p (val p Z q) (val p Y q) q.size m from no_tall hs d g
  intro m
  induction m with
  | zero =>
    refine ⟨_,U,Fin.elim0,Fin.elim0,?_,?_,?_,?_⟩ <;> exact fun i => i.elim0
  | succ _ ih =>
    obtain ⟨_,V,_,_,t⟩ := ih
    refine grow hs (t.up (U.prodSnd V)) (k.reindex (U.prodFst V)) _
      (size_reindex _ q).le (val_reindex _ _ _ _).ge (fun i => ?_)
    exact across z.desc (z.master.max (t.actor i).back) p q

public theorem up_master (z : Crown M N Z) :
    Master (send U M) (send U N) Z (.id _) := by
  have g : Contest (send U M) (send U N) Z (.id _) :=
    ⟨AF.scales_id _, Descends.eq z.descends_left (descends_diag U M),
      Descends.eq z.descends_right (descends_diag U N)⟩
  obtain ⟨_,_,r,Y,a,w⟩ := commanding hs M N U
  refine Master.transfer w (AF.scales_id _) (le_antisymm (Master.max w g) ?_)
  rintro ⟨n,p,q⟩
  change val p Y (q.map (r.ranked _)) ≤ val p Z q
  rw [← val_reindex p r Z q]
  exact high hs (z.reindex r) a p _
end OAI.NumberTheory.Langlands.Law.Optim
