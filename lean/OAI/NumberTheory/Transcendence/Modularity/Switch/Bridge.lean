module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Alternatives
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Nearby
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Good
public import OAI.NumberTheory.Transcendence.Modularity.EC.Torsion
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Weak
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Lift

/-!
# Switching

Here we put together the variation, local approximation and arithmetic.
We reduce the weak elliptic modularity task to the lifting interface,
arithmetic properties about the elliptic representation, and weak
modularity for an explicit list of four j-invariants (`OutlierTheorem`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Switch

open Arith Arith.Local Filter

def OutlierTheorem : Prop := ∀ (E : EC ℚ) (a b : ℚ), Short E a b →
  Outlier a b E.j → E.WeakModular

lemma cardTors {n : ℕ} (hn : n ≠ 0) : CardTors n :=
  fun _ _ _ _ E => E.card_torsion (Nat.cast_ne_zero.mpr hn)


section Local

variable {R K : Type} [NormedField R] [NormedField K] [CharZero K] [IsAlgClosed K]
    [NormedAlgebra R K]

lemma tr_mod (E : EC R) (p : Nat.Primes) (n : ℕ) (g : K ≃ₐ[R] K) :
    LinearMap.trace (ZMod (p.val^n)) _ (E.galTor _ g) = PadicInt.toZModPow n (E.trTate p g) :=
  E.trTate_mod
    ((E.map _).nsmul_surjective p.2.ne_zero)
    ((E.map _).tate_basis (Nat.cast_ne_zero.mpr p.2.ne_zero)).some n g

open Topology in
lemma stable (p : Nat.Primes) (n : ℕ) {E : EC R} {a b : R} (h : Short E a b)
    (iso : ∀ g : K ≃ₐ[R] K, Isometry g) :
    ∀ᶠ x : R × R in 𝓝 (a,b), ∀ F : EC R, Short F x.1 x.2 →
      ∀ g : K ≃ₐ[R] K,
        PadicInt.toZModPow n (E.trTate p g) = PadicInt.toZModPow n (F.trTate p g) := by
  let i := algebraMap R K
  have tend : Tendsto (Prod.map i i) (𝓝 (a,b)) (𝓝 (i a, i b)) :=
    ((continuous_algebraMap R K).prodMap (continuous_algebraMap R K)).tendsto (a,b)
  have hn := pow_pos p.2.pos n
  filter_upwards [tend.eventually (Nearby.eventually_close hn (cardTors hn.ne') (h.map i))]
    with x hx F hF g
  obtain ⟨e,k⟩ := hx _ (hF.map i)
  rw [← tr_mod, ← tr_mod]
  exact EC.trace_compatible e
    (k g.toRingHom ((iso g).norm_map_of_map_zero (map_zero g)) (E.map_map_gal g) (F.map_map_gal g))

end Local

variable (G : EC.GoodTheory) (L : WeakLift) {p : Nat.Primes} {E F : EC ℚ} {a b : ℚ}

lemma residual (u : E.Frame p) : Residual E (E.rho u).reduce :=
  (residual_iff E ((geometric E).nsmul_surjective p.2.ne_zero) _).mpr ⟨u,rfl⟩

lemma rebase (u : E.Frame p) (h : Congruent p (geometric E) (geometric F)) :
    ∃ v : F.Frame p, (F.rho v).reduce = (E.rho u).reduce := by
  obtain ⟨e,k⟩ := h
  exact (residual_iff F ((geometric F).nsmul_surjective p.2.ne_zero) _).mp
    ((residual u).transfer e (fun g => k g.toRingHom (E.map_map_gal g) (F.map_map_gal g)))

include G

lemma det_reduce (u : E.Frame p) : (E.rho u).reduce.det = cycMod p := by
  apply MonoidHom.ext
  intro g
  rw [GR.reduce, GR.det_map, G.det]
  rfl

lemma candidate (u : E.Frame p) (s : Sound (E.rho u).reduce) (hp : p.val ≤ 5) :
    (E.rho u).Candidate E.a :=
  ⟨G.continuous u, G.det u, (G.eventually u).mono (fun _ h => h.1),
    (G.eventually u).mono (fun _ h => h.2), Eventually.of_forall (G.hasse E),
    s.good (GR.continuous_reduce (G.continuous u)) (det_reduce G u) hp⟩

include L in
theorem byTwo (h : Short E a b) (s : Firm a b) : E.WeakModular := by
  obtain ⟨u⟩ := G.frame E p₂
  obtain ⟨c⟩ := h.cubic (residual u)
  exact L _ _ _ (candidate G u (c.sound s) (by decide)) (fun ne => False.elim (ne rfl))


include L in
theorem byOdd (h : Short E a b) (u : E.Frame p) (s : Sound (E.rho u).reduce)
    (k : Kind) (he : k.p = p.val) : E.WeakModular := by
  have small : p.val ≤ 5 := by rw [← he]; cases k <;> decide
  refine L _ _ _ (candidate G u s small) (fun _ S _ n => ?_)
  obtain ⟨l,hl,t,f⟩ := h.variation k (cardTors k.prime.ne_zero) qbar
  rw [he] at f
  have locs : ∀ᶠ z in l, ∀ q ∈ S, ∀ F : EC ℚ, Short F z.1 z.2 → ∀ (v : F.Frame p) (g : GQp q),
      PadicInt.toZModPow n (((F.rho v).loc q).tr g) =
        PadicInt.toZModPow n (((E.rho u).loc q).tr g) := by
    apply (eventually_all_finset S).mpr
    intro q _
    have near := stable (K := Qpbar q) p n (h.map (algebraMap ℚ ℚ_[q]))
      (fun g => isometry_algHom g.toAlgHom)
    filter_upwards [(t q).eventually near] with z hz F hF v g
    rw [GR.tr_loc, GR.tr_loc, G.trace_loc, G.trace_loc]
    exact (hz _ (hF.map _) g).symm
  obtain ⟨z,⟨firm,F,hF,c⟩,hz⟩ := (f.and locs).exists
  obtain ⟨v,e⟩ := rebase u c
  exact ⟨_,_, candidate G v (e.symm ▸ s) small, byTwo G L hF firm, e,
    fun q hq => hz q hq F hF v⟩

theorem weakIso (σ : E.Iso F) (h : E.WeakModular) : F.WeakModular := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨u⟩ := G.frame E p₂
  obtain ⟨v⟩ := G.frame F p₂
  use f
  filter_upwards [hf,G.eventually u,G.eventually v] with q h e k
  have eq : E.a q = F.a q := by
    apply Int.cast_injective (α := ℤ_[p₂])
    rw [← e.2, ← k.2, EC.rho_tr, EC.rho_tr]
    exact σ.trTate_eq _ _
  rwa [eq] at h

include L in
theorem assemblyStepWeak (H : OutlierTheorem) : EC.WeakTheorem := by
  intro F
  obtain ⟨E,a,b,h,⟨σ⟩⟩ := Short.normalize F
  apply weakIso G σ
  obtain ⟨u⟩ := G.frame E p₃
  obtain ⟨v⟩ := G.frame E p₅
  rcases alternatives h (residual u) (det_reduce G u) (residual v) (det_reduce G v)
    with s | s | s | s
  · exact byOdd G L h u s .three rfl
  · exact byOdd G L h v s .five rfl
  · exact byTwo G L h s
  · exact H E a b h s

end OAI.NumberTheory.Transcendence.Modularity.Switch
