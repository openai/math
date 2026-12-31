module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Boarding
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Price
import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceFreight

/-!
# Reframing pairs when paying joint coupons

Suppose a change of site in either slot, by some relation G, has no
effect on the capsule cuts. To deduce physical fee g from physical
fee f, it's then enough that we can reframe either or both sites
whenever g>f, landing somewhere where f makes the needed payment.
This must preserve eligibility (possibly paying some tier enlargement).

The proof doesn't need volume regularity, nor even the sky pressure
identification. We directly use the payment predicates at all tiers.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Mirror Epic Worth Supply Custodian

section

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {S : Type*} {B : ∀ i, (g i).N} (p : Crate U g S B)
  {a b : S → ℝ}

private theorem value_join
    (reframe : ∀ n, ∃ m, ∀ᶠ i in U.f, ∀ x ∈ (p.stall i).tier n,
      a ((p.stall i).tag x) < b ((p.stall i).tag x) →
        ∃ y ∈ (p.stall i).tier m,
          (p.stall i).seed y = (p.stall i).seed x ∧
          b ((p.stall i).tag x) ≤ a ((p.stall i).tag y)) :
    p.value (a ⊔ b) = p.value a := by
  have pay (E) : p.Pays (a ⊔ b) E ↔ p.Pays a E := by
    refine ⟨fun h => h.anti le_sup_left, ?_⟩
    intro h n ε hε
    obtain ⟨m,hm⟩ := reframe n
    filter_upwards [h n ε hε, h m ε hε, hm] with i hi hj hr x hx
    obtain e | e := lt_or_ge (a ((p.stall i).tag x)) (b ((p.stall i).tag x))
    · obtain ⟨y,hy,s,le⟩ := hr x hx e
      have c : (p.stall i).bill a y ≤ (p.stall i).bill (a ⊔ b) x := by
        exact sup_le_sup s.le (Depths.D_anti
          (mul_le_mul_of_nonneg_left (sup_le (e.le.trans le) le)
            (p.stall i).width_pos.le) _)
      exact (gap_anti_right c _).trans (hj y hy)
    · simpa only [Stall.bill, Pi.sup_apply, sup_of_le_left e] using hi x hx
  have full (E) : p.Full (a ⊔ b) E ↔ p.Full a E :=
    ⟨fun h => ⟨(pay _).1 h.pays, fun _ h' => h.spans _ ((pay _).2 h')⟩,
     fun h => ⟨(pay _).2 h.pays, fun _ h' => h.spans _ ((pay _).1 h')⟩⟩
  have price : p.Price (a ⊔ b) = p.Price a := by
    unfold Crate.Price; simp_rw [full]
  unfold Crate.value
  rw [price]

end

open FieldSetup.Scope Spire

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q} {s : Spire l}

variable (G : ∀ u : l.Quake, u.Pair → u.Pair → Prop)

def Port (n : ℕ) {u : l.Quake} (x : u.Pair) :=
  x.Tier n ∧ x.Anchored ((n : ℝ)+1)⁻¹ n

lemma Port.mono {u : l.Quake} {x : u.Pair} {n m} (h : Port n x) (e : n ≤ m) :
    Port m x :=
  ⟨h.1.mono e, h.2.mono (by gcongr) e⟩

private lemma port_cast {u v : l.Quake} (e : u = v) (x : u.Pair) (n) :
    Port n (castPair e x) ↔ Port n x := by cases e; rfl

private lemma cast_rel {u v : l.Quake} (e : u = v) (x : u.Pair) (y : v.Pair) (n)
    (r : G v (castPair e x) y) (p : Port n y) :
    G u x ((castPair e).symm y) ∧ Port n ((castPair e).symm y) := by cases e; exact ⟨r,p⟩

def Glides (s : Spire l) (f g : s.Pair → ℝ) (n m : ℕ) : Prop :=
  ∀ x y, Port n x → Port n y → f (x,y) < g (x,y) →
    ∃ x' y', G _ x x' ∧ G _ y y' ∧ Port m x' ∧ Port m y' ∧ g (x,y) ≤ f (x',y')

def Glide (s : Spire l) (f g : s.Pair → ℝ) : Prop :=
  ∀ n, ∃ m, Glides G s f g n m

section pose

variable {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}

private lemma pose {f g : s.Pair → ℝ} {n m}
    (glide : Glides G s f g n m) (hs : s.x ≠ s.y)
    (st : s.Stays v) (e : Z = s.slots)
    (P : v.Pose Z) (port : ∀ k, Port n (P.pair k))
    (hlt : f (st.both e P) < g (st.both e P)) :
    ∃ P' : v.Pose Z, P'.offset = P.offset ∧
      (∀ k, G _ (P.pair k) (P'.pair k) ∧ Port m (P'.pair k)) ∧
      g (st.both e P) ≤ f (st.both e P') := by
  subst Z
  obtain ⟨x,y',hx,hy,px,py,cost⟩ := glide (st.left P) (st.right P)
    ((port_cast st.x ..).2 (port _)) ((port_cast st.y ..).2 (port _)) hlt
  let i : s.slots := ⟨s.x,s.x_mem⟩
  let j : s.slots := ⟨s.y,s.y_mem⟩
  let P' : v.Pose s.slots :=
    ⟨Function.update (Function.update P.pair j ((castPair st.y).symm y'))
       i ((castPair st.x).symm x), P.offset⟩
  have hi : P'.pair i = (castPair st.x).symm x :=
    Function.update_self ..
  have hj : P'.pair j = (castPair st.y).symm y' := by
    dsimp only [P']
    rw [Function.update_of_ne (show j ≠ i from fun h => hs (congrArg Subtype.val h.symm))]
    exact Function.update_self ..
  refine ⟨P',rfl, ?_, ?_⟩
  · intro k
    have : k = i ∨ k = j := by
      have hk : k.val ∈ ({s.x,s.y} : Finset ℕ) := k.property
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      exact hk.imp Subtype.ext Subtype.ext
    rcases this with rfl|rfl
    · rw [hi]; exact cast_rel G st.x _ _ _ hx px
    · rw [hj]; exact cast_rel G st.y _ _ _ hy py
  · change g _ ≤ f (castPair st.x (P'.pair i), castPair st.y (P'.pair j))
    rw [hi,hj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact cost

end pose

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {H : Fleet R q}

def Ferries (H : Fleet R q) : Prop :=
  ∀ (d : Bus H l) A, A ⊆ d.mask → A.Nonempty →
    ∀ᶠ i in d.U.f, ∀ P Q : d.r.poses A i, Q.offset = P.offset →
      (∀ k, G _ (P.pair k) (Q.pair k)) →
      let cuts := (d.r.capsule (fun i => (d.q i).vox) (H.ore S).gears ⊤ A).cut i
      cuts Q = cuts P

private theorem ride (h : Ferries G H) (d : Bus H l) {g : d.I → Gear} {b : Books g}
    (k : d.Train g b)
    (hs : s.x ≠ s.y) (st : ∀ i, s.Stays (d.r.v i))
    {A : Badges} (e : A.slots = s.slots) (sub : A ⊆ d.mask) (ne : A.Nonempty)
    {f a : s.Pair → ℝ} (glide : Glide G s f a) :
    (d.journal (A := A) (fun i => (st i).both e) k).gain f (f ⊔ a) = 0 := by
  let site i := (st i).both e
  have eq : (d.convey k A).crate (d.r.store A site) d.U = (d.journal site k).crate :=
    Spark.ship_eq_reg ..
  rw [Register.gain, ←eq]
  apply sub_eq_zero.mpr
  apply value_join
  intro n
  obtain ⟨m,hm⟩ := glide n
  refine ⟨m, ?_⟩
  filter_upwards [h d A sub ne] with i hi
  intro P hP lt
  change d.r.Quay A n i P at hP
  obtain ⟨Q, off, hQ, pay⟩ :=
    pose G hm hs (st i) e P (fun k => ⟨hP.1.tier k,hP.2 k⟩) lt
  refine ⟨Q, ?_, ?_, pay⟩
  · change d.r.Quay A m i Q
    refine ⟨⟨fun k => (hQ k).2.1, ?_⟩, fun k => (hQ k).2.2⟩
    unfold Venue.Pose.Inside
    rw [off]
    exact hP.1.inside
  · exact congrArg ((d.convey k A).label i).red (hi P Q off (fun k => (hQ k).1))

open PIT

variable {y : ℕ → S.QuakeShape} {t : Terrain l y} {I : Type}
  {M : Machine I} {p : Lamps M} {h : Holders p}
  {b : Books h.gears} {P : Parade H t b}
  {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair}

/-- A joint site glide implies full annual payment of the corresponding fee. -/
theorem ferry (hh : Ferries G H) (hs : s.x ≠ s.y)
    (d : P.Display r D z) {f g : s.Pair → ℝ}
    (glide : Glide G s f g) :
    ∀ᶠ i in r.U.f, ∀ A, ok r D i A →
      (reg D z i A).gain f (f ⊔ g) = 0 := by
  filter_upwards [d.ready.days] with i o A hA
  have listed := d.prints.listed hA
  rw [d.prints.reg_day o hA]
  exact ride G hh o.ride o.train hs (fun _ => d.stays) listed.slots
    listed.sub listed.ne glide

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
