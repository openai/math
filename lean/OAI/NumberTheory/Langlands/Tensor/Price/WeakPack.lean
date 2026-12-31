module

public import OAI.NumberTheory.Langlands.Tensor.Price.Weak
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! # Packing comparisons through endpoint contexts -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {K X V U I J : Type} [Field K] {p : Price X K} {s : Finset X}

public theorem support_pack [Countable I]
    {x : Sheet X (I → V)} (hx : x.support ⊆ s)
    {a : Format X I} (ha : a.On s) :
    (x.pack a).support ⊆ s := by
  unfold Sheet.pack Sheet.packScore
  exact Sheet.support_zipWith hx (Sheet.mk_on' (a := .zero a) ha)

private theorem zip_pack [Countable I] (x : Sheet X (I → V)) (z : Sheet X U)
    (a : Format X I) {B : Type} (f : V → U → B) :
    (x.pack a).zipWith z f = (x.zipWith z (fun v t i => f (v i) t)).pack a := by
  induction x using Sheet.inductionOn
  induction z using Sheet.inductionOn
  simp only [Sheet.pack_mk, Sheet.zipWith_mk]
  exact Sheet.reindex ⟨fun ((i,j),k) => ((i,k),j), fun ((i,k),j) => ((i,j),k),
    fun _ => rfl, fun _ => rfl⟩ (fun _ _ _ => and_right_comm)
    (fun _ => add_right_comm ..) (fun _ => rfl)

variable [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

section

variable [DecidableEq I]

private def delta (i : I) (v : V) : I → V :=
  fun k => if k = i then v else 0

private theorem Probe.delta_fork [SheetAPI] [Countable I] {τ} (hp : p.Law τ)
    {q : Sheet X V → EReal} (hq : p.Probe s q)
    {a : Format X I} (ha : a.On s) (i : I)
    (hs : s.Nonempty) {x : Sheet X (I → V)} (hx : x.support ⊆ s)
    {z : Sheet X V} (hz : z.support ⊆ s) :
    q ((Sheet.fork s x (z.map (delta i))).pack a) = q (.fork s (x.pack a) z) := by
  have hi : (z.map (delta i)).support ⊆ s := by simpa
  have h := support_pack hx ha
  rw [Sheet.pack_fork hs hx hi ha, Sheet.fork_comm hs h (support_pack hi ha),
    Sheet.fork_comm hs h hz]
  induction z using Sheet.inductionOn
  rw [Sheet.map_mk, Sheet.pack_mk]
  refine ((hq.fork hs _ h).pad hp ?_ (fun l => (l,i)) ?_ (fun _ => (add_zero _).symm)).symm
  · exact (Sheet.mk_on hz).prod ha
  constructor
  · simp
  · simp [delta]
  · rintro ⟨l,j⟩ hl
    exact ite_eq_right (fun e => hl ⟨_, Prod.ext rfl e.symm⟩)

end

variable [Fintype I] [Countable J]

@[expose] public def pushVec (M : Matrix J I K) (v : I → V) (j : J) : V :=
  ∑ i, M j i • v i

omit [Countable J] in
private theorem pushVec_natural (M : Matrix J I K) (v : I → V) (f : V →ₗ[K] U) (j : J) :
    f (pushVec M v j) = pushVec M (fun i => f (v i)) j := by
  simp [pushVec]

variable [SheetAPI] {τ} (hp : p.Law τ)
include hp

/-- Any packing matrix with a through-channel and the terminal price bound
gives a contextual comparison. Pass through inactive branches on the
through-channel (only zero padding). -/
private theorem weak_pack [DecidableEq I] [DecidableEq J]
    {a : Format X I} (ha : a.On s) {b : Format X J} (hb : b.On s)
    (M : Matrix J I K) (i₀ j₀) (through : ∀ j, M j i₀ = if j = j₀ then 1 else 0)
    (fee : ℝ)
    (cost : ∀ y : Sheet X (I → K),
      p.cost ((y.map (pushVec M)).pack b) ≤ p.cost (y.pack a) + fee)
    {x : Sheet X (I → V)} (hx : x.support ⊆ s) :
    p.Weak s ((x.map (pushVec M)).pack b) (x.pack a) fee := by
  intro q hq
  induction hq with
  | read z =>
    simp only [zip_pack, Sheet.zipWith_map_left, pushVec_natural]
    rw [←Sheet.map_zipWith x z (fun v f i => f (v i)) (pushVec M)]
    exact cost _
  | zip _ z hz ih =>
    simp only [zip_pack, Sheet.zipWith_map_left, pushVec_natural]
    rw [←Sheet.map_zipWith x z (fun v f i => f (v i)) (pushVec M)]
    exact ih (Sheet.support_zipWith hx hz)
  | @fork V _ _ q hq hs z hz ih =>
    have m : (x.map (pushVec M)).support ⊆ s := by simpa
    have n : (z.map (delta i₀)).support ⊆ s := by simpa
    dsimp only
    rw [←hq.delta_fork hp ha i₀ hs hx hz, ←hq.delta_fork hp hb j₀ hs m hz]
    have : (z.map (delta i₀)).map (pushVec M) = z.map (delta j₀) := by
      rw [Sheet.map_map]
      congr 1
      funext v j
      simp [pushVec,delta,through]
    rw [←this, ←Sheet.map_fork]
    exact ih (Sheet.support_fork hs hx n)

namespace Law

variable (hz : τ.side = 0)
include hz

public theorem weak_diag [Nonempty I] {t : Finset X} (ht : t.Nonempty) (hs : t ⊆ s)
    {z : X} (h : z ∈ t)
    {x : Sheet X (I → V)} (hx : x.support ⊆ s) :
    p.Weak s (x.pack (.single z)) (x.pack (.diag t ht)) 0 ∧
    p.Weak s (x.pack (.diag t ht)) (x.pack (.single z)) (p.width τ t * Real.log (Nat.card I)) := by
  classical
  let i : I := Classical.ofNonempty
  let M : Matrix I I K := Matrix.of (fun j i => if j = i then 1 else 0)
  have e : pushVec (V := V) M = id := by funext v j; simp [pushVec,M]
  have e' : pushVec (V := K) M = id := by funext v j; simp [pushVec,M]
  have single : (Format.single (α := I) z).On s := Format.on_single (hs h)
  have diag : (Format.diag (α := I) t ht).On s := (Format.on_diag ht).mono hs
  have d := hp.sheet.pack_diag hz (ι := I)
  constructor
  · simpa only [e, Sheet.map_id] using weak_pack hp diag single M i i (fun _ => rfl) 0
      (fun y => by simpa only [e',Sheet.map_id,EReal.coe_zero,add_zero] using (d y t ht z h).1) hx
  · simpa only [e, Sheet.map_id] using weak_pack hp single diag M i i (fun _ => rfl) _
      (fun y => by simpa only [e',Sheet.map_id] using (d y t ht z h).2) hx

private def reserve (v : J → V) : Option J → V
  | none => 0
  | some j => v j

omit hz in
private theorem probe_reserve {z : X} (h : z ∈ s)
    {x : Sheet X (J → V)} (hx : x.support ⊆ s)
    {q : Sheet X V → EReal} (hq : p.Probe s q) :
    q ((x.map reserve).pack (.single z)) = q (x.pack (.single z)) := by
  induction x using Sheet.inductionOn
  rw [Sheet.map_mk, Sheet.pack_mk, Sheet.pack_mk]
  symm
  refine hq.pad hp ?_ (fun ji => (ji.1,some ji.2)) ?_ (fun _ => rfl)
  · exact (Sheet.mk_on hx).prod (Format.on_single h)
  constructor
  · simp
  · exact fun _ => rfl
  · rintro ⟨l,_|j⟩ e
    · rfl
    · exact (e ⟨(l,j),rfl⟩).elim

public theorem weak_matrix {z : X} (h : z ∈ s)
    {x : Sheet X (I → V)} (hx : x.support ⊆ s)
    (M : Matrix J I K) (hM : ∀ j i, τ.abs (M j i) ≤ 1) :
    p.Weak s ((x.map (pushVec M)).pack (.single z)) (x.pack (.single z)) 0 := by
  classical
  let N : Matrix (Option J) (Option I) K := Matrix.of fun
    | none, none => 1
    | some j, some i => M j i
    | _, _ => 0
  have through : ∀ j, N j none = if j = none then 1 else 0 := by
    rintro (_|_) <;> simp [N]
  have hN : ∀ j i, τ.abs (N j i) ≤ 1 := by
    rintro (_|_) (_|_) <;> simp [N,hM] <;> simp [Tariff.abs_eq_abv]
  have e : (x.map (pushVec M)).map reserve = (x.map reserve).map (pushVec N) := by
    rw [Sheet.map_map, Sheet.map_map]
    congr 1
    funext v j
    cases j <;> simp [pushVec,N,reserve,Fintype.sum_option]
  intro q hq
  have m : (x.map (pushVec M)).support ⊆ s := by simpa
  rw [←probe_reserve hp h hx hq, ←probe_reserve hp h m hq,e]
  refine weak_pack hp (Format.on_single h) (Format.on_single h) N _ _ through
    0 ?_ (by simpa) hq
  intro y
  simpa only [EReal.coe_zero, add_zero, finsum_eq_sum_of_fintype] using!
    hp.sheet.pack_matrix hz y z N hN


public theorem weak_single {z : X} (h : z ∈ s)
    (v : I → V) (w : J → V) (M : Matrix J I K) (hM : ∀ j i, τ.abs (M j i) ≤ 1)
    (hw : ∀ j, ∑ i, M j i • v i = w j) :
    p.Weak s (.mk (.single z 0) w) (.mk (.single z 0) v) 0 := by
  have h' := hp.weak_matrix hz h (x := Sheet.singleton v) (by simp) M hM
  rw [Sheet.map_singleton, show pushVec M v = w from funext hw] at h'
  simp only [Sheet.pack, Sheet.packScore, Sheet.singleton_zipWith, Sheet.map_mk] at h'
  exact h'

end Law

omit hp [SheetAPI] [Module K U] [AddCommGroup U] in
public theorem pack_unit (x : Sheet X (Unit → U)) (z : X) :
    x.pack (.single z) = x.map (fun v => v ()) := by
  induction x using Sheet.inductionOn
  rw [Sheet.pack_mk, Sheet.map_mk]
  refine Sheet.reindex (.prodPUnit _) ?_ (fun _ => (add_zero _).symm) (fun _ => rfl)
  simp

namespace Law

public theorem weak_collapse (hz : τ.side = 0) {z : X} (h : z ∈ s)
    {x : Sheet X (I → V)} (hx : x.support ⊆ s) :
    p.Weak s (x.map fun v => ∑ i, v i) (x.pack (.single z)) 0 := by
  have k := hp.weak_matrix hz h hx (Matrix.of (fun (_ : Unit) _ => 1))
    (by simp [Tariff.abs_eq_abv])
  simpa only [pack_unit, Sheet.map_map, pushVec, Matrix.of_apply, one_smul] using k

public theorem weak_broadcast (hz : τ.side = 0) {z : X} (h : z ∈ s)
    {x : Sheet X V} (hx : x.support ⊆ s) (m : J → K) (hm : ∀ j, τ.abs (m j) ≤ 1) :
    p.Weak s ((x.map fun v j => m j • v).pack (.single z)) x 0 := by
  let mtx := Matrix.of (fun j (_ : Unit) => m j)
  have k := hp.weak_matrix hz h (x := x.map (fun v _ => v)) (by simpa) mtx (fun j _ => hm j)
  have e : (fun v : V => pushVec mtx (fun _ => v)) = (fun v j => m j • v) := by
    funext v j; simp [pushVec,mtx]
  rw [pack_unit, Sheet.map_map, e, Sheet.map_map] at k
  simpa only [show (fun v : V => v) = id from rfl, Sheet.map_id] using k

public theorem weak_kill (hz : τ.side = 0) (hs : s.Nonempty)
    {x : Sheet X V} (hx : x.support ⊆ s) :
    p.Weak s (x.map fun _ => 0) x 0 := by
  obtain ⟨_,h⟩ := hs
  simpa only [pack_unit, Sheet.map_map, zero_smul] using
    hp.weak_broadcast hz h hx (fun _ : Unit => 0) (by simp [Tariff.abs_eq_abv])

end Law
end OAI.NumberTheory.Langlands.Tensor.Price
