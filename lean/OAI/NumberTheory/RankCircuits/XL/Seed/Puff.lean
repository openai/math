module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Grid
public import OAI.NumberTheory.RankCircuits.XL.Seed.Breath

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {S : Finset Nat.Primes}

namespace Weft

variable {c : ℝ} {d : ℕ} (w : Weft K S c d)

def gust (w : Weft K S c d) : AddSubgroup (Token K) where
  carrier := {x | Lining S d (x.raw-1)}
  zero_mem' := by simpa using (Lining.zero (K := K) (S := S) (d := d))
  add_mem' := fun hx hy ↦ w.unit_mul hx hy
  neg_mem' {x} hx := by change Lining _ _ _; rw [Token.neg]; exact w.unit_inv hx

lemma gust_stable : tokens.Stable w.gust := by
  intro g x hx
  change Lining _ _ _
  simpa using Lining.deck hx g

lemma lifted (Q : Subgroup (Deck K)) : (tokens.sub w.gust_stable).Clear Q := by
  intro b hb
  let := Fintype.ofFinite Q
  let f (g : Q) := (b g).val.raw
  have hf g : Lining S d (f g - 1) := (b g).2
  have mul (g h : Q) : f (g*h) = f g * g.val (f h) := by
    unfold f; rw [hb]; rfl
  have pos : (Nat.card Q : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let y := (∑ g, f g) / (Nat.card Q : K)
  have close : Soft S c (y-1) := by
    rw [show y-1 = ∑ g : Q, (f g - 1) / Nat.card Q by
      simp [y, ← Finset.sum_div,Finset.sum_sub_distrib,sub_div,
        ← Nat.card_eq_fintype_card,pos]]
    exact Soft.sum w.pos.le fun g _ ↦ w.small Q (hf g)
  have ne := w.soft_ne close
  have eq (g : Q) : f g * g.val y = y := by
    unfold y
    rw [map_div₀,map_natCast,map_sum,mul_div_assoc',Finset.mul_sum]
    simp_rw [← mul]
    rw [show ∑ h, f (g*h) = _ from Equiv.sum_comp (Equiv.mulLeft g) f]
  have inv (g : Q) : Lining S d (g.val y - y) := by
    have soft : Soft S c (g.val y - 1) := by
      simpa using close.map g.val.toAlgHom.toRingHom
    simpa [sub_mul, eq] using (w.mul_one (hf g) soft).neg
  obtain ⟨x,hx,fix⟩ := Lining.fixed Q (fun g hg ↦ inv ⟨g,hg⟩)
  have hy := w.ratio hx close
  have hy' := w.soft_ne (w.soft hy)
  refine ⟨⟨Token.of _ hy',hy⟩, fun g ↦ ?_⟩
  rw [eq_sub_iff_add_eq]
  apply Subtype.ext
  apply Token.ext
  change f g * (x/y) = g.val (x/y)
  rw [map_div₀,fix _ g.2,← mul_div_assoc]
  exact (div_eq_div_iff ne ((map_ne_zero _).mpr ne)).mpr (by rw [mul_comm (f g),mul_assoc,eq])

end Weft

open North Filter Topology

lemma hush (S : Finset Nat.Primes) {n : ℕ} (hn : 0 < n) :
    ∃ r > 0, ∀ p ∈ S, ∀ x : QL p, x^n = 1 → ‖x - 1‖ ≤ r → x = 1 := by
  have e : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x ∈ (Polynomial.nthRoots n (1 : QL p)).toFinset,
      ‖x-1‖ ≤ r → x = 1 := (eventually_all_finset _).mpr fun p _ ↦
    (eventually_all_finset _).mpr fun x _ ↦ by
      by_cases h : x=1
      · exact Eventually.of_forall fun _ _ ↦ h
      · exact (eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr h)))).mono
            fun _ le hi ↦ (le.not_ge hi).elim
  obtain ⟨r,b,pos⟩ := (e.and self_mem_nhdsWithin).exists
  exact ⟨r,pos,fun p hp x hx ↦ b p hp x (by simpa [Polynomial.mem_nthRoots hn])⟩

namespace Weft

def Precise (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) (r : ℝ) : Prop :=
  ∀ x : Scroll K, Soft S r (x.1.raw - 1) → divAdd x.1 = 0 → etch x = 0 → x = 0

lemma precise (K : Type) [Field K] [NumberField K] (hS : S.Nonempty) :
    ∃ r > 0, Precise K S r := by
  obtain ⟨n,hn,k⟩ := etch_kill (K := K)
  obtain ⟨r,hr,u⟩ := hush S hn
  obtain ⟨p,hp⟩ := hS
  obtain ⟨a⟩ : Nonempty (Emb K) := inferInstance
  refine ⟨r,hr,fun x hx dx ex ↦ ?_⟩
  have eq := k _ dx ex
  have fst : x.1.raw^n = 1 := congrArg (fun y : Scroll K ↦ y.1.raw) eq
  refine Prod.ext (Token.ext (a.injective ((via p).injective ?_))) ?_
  · change via p (a x.1.raw) = via p (a 1)
    rw [map_one,map_one]
    exact u p hp _ (by rw [← map_pow, ← map_pow, fst,map_one,map_one]) (by simpa using hx hp a)
  · simpa [hn.ne'] using congrArg Prod.snd eq

variable {c : ℝ} {d : ℕ}

def breath (w : Weft K S c d) (h : Precise K S c) : Breath K S where
  U := w.gust
  stable := w.gust_stable
  calm _ hx := w.calm hx
  open_ball := by
    obtain ⟨r,hr,a⟩ := Lining.floor K S d
    exact ⟨r,hr,fun _ ↦ a _⟩
  rises := w.lifted
  faithful x hx := h x (w.soft hx)

end Weft

/-- A single descent step in congruence groups with normal
quotient at p. -/
structure Puff (b b' : Breath K S) (p : Nat.Primes) where
  le : b'.U ≤ b.U
  π : b.U →+ (Arch K → ZMod p)
  sync : b.action.Sync (rails.row (ZMod p)) π
  surj : Function.Surjective π
  test (x : b.U) : π x = 0 ↔ x.val ∈ b'.U

def pebble (p : Nat.Primes) (x : ℚ) : ZMod p :=
  if h : ‖(x : ℚ_[p])‖ ≤ 1 then PadicInt.toZMod ⟨(x:ℚ_[p]),h⟩ else 0

lemma pebble_nat (p : Nat.Primes) (n : ℕ) : pebble p n = n := by
  rw [pebble,dite_eq_left (by simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[p] n),
    ← map_natCast PadicInt.toZMod]
  congr 1

lemma pebble_add {p} (hp : p ∈ S) {x y : ℚ} (hx : Soft S 1 x) (hy : Soft S 1 y) :
    pebble p (x+y) = pebble p x + pebble p y := by
  unfold pebble
  rw [dite_eq_left (Soft.rat.mp (hx.add hy) p hp),dite_eq_left (Soft.rat.mp hx p hp),
    dite_eq_left (Soft.rat.mp hy p hp), ← map_add]
  congr 1

lemma pebble_zero {p} (hp : p ∈ S) {x : ℚ} (hx : Soft S 1 x) :
    pebble p x = 0 ↔ Soft S 1 (x / p.val) := by
  rw [pebble,dite_eq_left (Soft.rat.mp hx p hp), ← RingHom.mem_ker,
    PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  rw [Soft.rat (x := _/_)]
  suffices local_ : _ ↔ ‖((x / p.val : ℚ) : ℚ_[p])‖ ≤ 1 from local_.trans
    ⟨fun b q hq ↦ by
      by_cases e : q = p
      · subst q; exact b
      rw [Rat.cast_div,Rat.cast_natCast,norm_div, Padic.norm_natCast_eq_one_iff.mpr
        ((Nat.coprime_primes q.prop p.prop).mpr (e ∘ Subtype.ext)), div_one]
      exact Soft.rat.mp hx q hq, fun b ↦ b p hp⟩
  rw [Rat.cast_div,Rat.cast_natCast,norm_div,div_le_one (norm_pos_iff.mpr
    (Nat.cast_ne_zero.mpr p.prop.ne_zero)),Padic.norm_p]
  simpa using (PadicInt.norm_le_pow_iff_mem_span_pow
    (⟨_, Soft.rat.mp hx p hp⟩ : ℤ_[p]) 1).symm

lemma puff_exists (K : Type) [Field K] [NumberField K] {p} (hp : p ∈ S)
    {r : ℝ} (hr : 0 < r) :
    ∃ b b' : Breath K S, b.Thin r ∧ Nonempty (Puff b b' p) := by
  have hS : S.Nonempty := ⟨p,hp⟩
  obtain ⟨t,ht,k⟩ := Weft.precise K hS
  obtain ⟨c,hc,d,w,w',mul⟩ := weft_pair K hS p (lt_min hr ht)
  have precise : Weft.Precise K S c := fun x hx ↦ k x (hx.mono (le_min_iff.mp hc).2)
  let b := w.breath precise
  let b' := w'.breath precise
  let f (x : K) (σ : Arch K) : ZMod p := pebble p (mesh (x/d) σ)
  have add {x y} (hx : Lining S d x) (hy : Lining S d y) :
      f (x+y) = f x + f y := funext fun σ ↦ by
    unfold f
    rw [add_div,map_add,Pi.add_apply]
    exact pebble_add hp (hx σ) (hy σ)
  have zero {x} (hx : Lining S d x) :
      f x = 0 ↔ Lining S (d*p.val) x := by
    rw [Lining,Nat.cast_mul,← div_div,Grid,funext_iff]
    exact forall_congr' fun σ ↦ by
      unfold f
      rw [Pi.zero_apply,pebble_zero hp (hx σ), Lining.mesh_div p.val]
  have add' {x y} (hx : x ∈ b.U) (hy : y ∈ b.U) :
      f ((x+y).raw-1) = f (x.raw-1) + f (y.raw-1) := by
    change Lining S d _ at hx hy
    have v := mul _ _ hx (w.soft hy)
    have v0 := v.lower p.prop.ne_zero
    rw [Token.add,show x.raw*y.raw-1 = x.raw-1+(y.raw-1)+(x.raw-1)*(y.raw-1) by ring,
      add (hx.add hy) v0,add hx hy,(zero v0).mpr v,add_zero]
  refine ⟨b,b', fun _ hx ↦ (w.soft hx).mono (le_min_iff.mp hc).1, ⟨{
    le := fun _ h ↦ Lining.lower p.prop.ne_zero h
    π := {
      toFun := fun x ↦ f (x.val.raw - 1)
      map_zero' := (zero b.U.zero_mem).mpr b'.U.zero_mem
      map_add' := fun x y ↦ add' x.2 y.2
    }
    test := fun x ↦ zero x.2
    sync := fun g x ↦ funext fun σ ↦ ?_
    surj := ?_
  }⟩⟩
  · change f (g x.val.raw - 1) σ = f _ _
    unfold f
    rw [← mesh_deck,map_div₀ g,map_sub g,map_one g,map_natCast g]
  · intro z
    let y := mesh.symm (fun σ ↦ ((z σ).val : ℚ))
    let x := y*d + 1
    have e : (x-1)/d = y := by simp [x,w.ne]
    have hx : Lining S d (x-1) := fun σ ↦ by
      simp only [e,y,LinearEquiv.apply_symm_apply]; exact Soft.nat _
    refine ⟨⟨Token.of x (w.soft_ne (w.soft hx)),hx⟩,funext fun σ ↦ ?_⟩
    change f (x-1) σ = z σ
    simp only [f,e,y,LinearEquiv.apply_symm_apply,pebble_nat,ZMod.natCast_zmod_val]

lemma breath_exists (K : Type) [Field K] [NumberField K] (hS : S.Nonempty)
    {r : ℝ} (hr : 0 < r) : ∃ b : Breath K S, b.Thin r := by
  obtain ⟨b,_,t,_⟩ := puff_exists K hS.choose_spec hr
  exact ⟨b,t⟩

end OAI.NumberTheory.RankCircuits.XL.Seed
