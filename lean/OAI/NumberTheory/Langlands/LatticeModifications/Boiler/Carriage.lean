module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Dials
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Embers

/-!
# Deliver multi-way

At a common charged fee (zero in the first slot). Even in the bank,
one cue works simultaneously: geometrically, second slots also agree
since first slots do. Only here in the multi-way argument do we actually
ask for `Carries`; it chooses the fee for the second slots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open CategoryTheory.Langlands
open Filter Supply Vacuum Dust Kiln Custodian
open Mirror (Gear)
open Pillar (Orchard)
open scoped Ac

namespace Sector

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {b : Books g}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {sh : ℕ → S.QuakeShape} {r : Station I l sh}
variable [Serre.Available.{0}] {v : Viewport U}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {O : BoxOffice C r v}
variable {M : Manometer} {T : Guides} {d : ℕ} {H : Shelf} {vol : Volume}
  {rate : I → RateCard}
variable {Z : Finset ℕ} {σ : Type} {P : Orchard σ} {x : Badges → σ → ℝ}
variable {W : Wallet U g P.S b} {pic : O.Still P.S}
variable (s : Sector M T d H vol rate O Z P x W pic)
local notation "ok" => Allowed H.inventory Z
local notation "n" => Fintype.card (S.Pegboard Z)
include s

variable {R ε δ : ℝ}
variable (D : Scale M d T R ε δ)
include D
local notation "mass" => Scale.ceiling M d R ε δ

variable {K : Type} [Fintype K] [Nonempty K]
variable {X Y : K → Badges} {A : Badges} {toll : ℝ}

lemma carriage (api : Hum.GiftAPI) (t : Tick U g) (hz : Z = H.active.slots)
    (hx : ∀ j, H.Multi (X j)) (hy : ∀ j, H.Multi (Y j)) (ha : H.Multi A)
    (m : ∀ j, CatWords (X j) (Y j) A)
    (eq : ∀ j k, (X j).width = (X k).width)
    (up : UpTo R A)
    (margin : toll = 0 ∧ (∀ j, Balanced (Y j)) ∨
      toll = Scale.tol M d T R ε δ ∧ (∀ j, Fat δ (Y j)))
    (route : Route r Z b X Y A (pilot (T n) (fare ε mass)).N U) :
    ∀ᶠ i in U.f, Passage b X Y A i ⊥ (rate i).unit (t.a i) ε toll := by
  have px (j) : ok (X j) := hz.symm ▸ Allowed.multi (hx j)
  have py (j) : ok (Y j) := hz.symm ▸ Allowed.multi (hy j)
  have pa : ok A := hz.symm ▸ Allowed.multi ha
  obtain ⟨k⟩ := (inferInstance : Nonempty K)
  have add (j) := s.add (px j) (py j) pa (m j)
  have left (j) := s.same (px j) (px k) (eq j k)
  let w := x (Y k)
  have right (j) : x (Y j) = w :=
    add_left_cancel (a := x (X k)) (by rw [show w = x (Y k) from rfl, ← add k,
      ← left j, ← add j])
  obtain ⟨f,c,hc,live,hweak,fee,deep,upper,lower⟩ :=
    s.fits.carries hz R δ _ D.r D.margin D.tip_pos _ _ (hx k) (hy k) (m k).disj
      ((m k).eq.symm ▸ up)
      (margin.elim (fun h => .inr (h.2 k)) fun h => .inl (h.2 k))
  obtain ⟨η,sh,bound,cost⟩ := D.shift U g fee deep
  let q := P.cue ok x w f
  have gig := s.concerts w f live
  have nn := live.valid.nonneg s.debit
  have first (j) : q.plays (X j) 0 c :=
    ⟨px j,.zero,le_rfl,one_pos.trans_le hc,by rw [left j, sub_zero]; exact hweak⟩
  have second (j) : q.plays (Y j) f 1 :=
    ⟨py j,live.valid,nn,one_pos,by
      rw [right j,one_smul,one_smul,sub_self,sub_self]
      exact s.sound.weak_zero⟩
  have third : q.plays A f (c+1) :=
    ⟨pa,live.valid,nn,by linarith only [hc],by
      rw [add k,right k,add_smul,one_smul,add_sub_add_right_eq_sub,
          add_smul,one_smul,add_sub_cancel_right]
      exact hweak⟩
  let u j := (s.gauge (px j)).plain t (first j)
  let v j := (s.gauge (py j)).charged t sh nn bound (second j)
  let z := (s.gauge pa).charged t sh nn bound third
  have price : q.budget * Hum.vol n 1 = P.gross w := (s.budget w f 1).trans (by simp)
  have trip : Trip r Z (T n) t u v z c 1 mass ε toll η (Scale.bound M R) := {
    positive := D.e
    price := Scale.ceiling_pos ..
    pos := one_pos
    le := hc
    dim := by
      rw [s.peg, s.fits.dim, ← pa.slots]
      exact Nat.mul_pos D.dim (Finset.card_pos.mpr (pa.ne.image _))
    tunes := D.tunes _
    shift := sh
    cost := cost
    left _ := le_rfl
    right _ := le_rfl
    upper := (s.budget w f c).trans_le (upper.trans (le_max_left ..))
    lower := by
      dsimp only
      rw [price]
      rcases margin with ⟨rfl,_⟩ | ⟨rfl,fat⟩
      · exact mul_nonneg (temp_pos _ _ _ (fare_pos D.e (Scale.ceiling_pos ..))).le
          (s.sound.gross_nonneg live.wide)
      · exact D.lower s.peg_le ((min_le_left ..).trans (lower (fat k)))
    full j := by
      change _ = _ * (_ * Hum.vol _ 1)
      rw [price]
      have same : x (v j).A = w := right j
      rw [← same]
      refine s.prize _ (py j) ?_
      rw [same]
      exact live
    mix j := ⟨m j,zero_add f,zero_add η⟩
    route := route
    exact _ := ⟨rfl,rfl⟩
    final := (s.gauge pa).charged_base t sh nn bound third
    bound := s.bound t D.r pa up
  }
  filter_upwards [trip.pack api s.broadcast gig,s.meter pa,
    eventually_all.mpr (fun j => s.meter (px j)),eventually_all.mpr (fun j => s.meter (py j))]
    with i hp mz mx my
  exact passage_of_meter (m := fun a => (W a).money.unit i) mx my mz hp

end Sector

lemma multi {H : Shelf} {A B} (a : H.Multi A) (b : H.Multi B) : H.Multi (A ∪ B) :=
  ⟨Finset.union_subset a.sub b.sub,a.nonempty,
    by rw [Badges.face, Finset.image_union]; exact Finset.union_subset a.face b.face,
    by
      rw [Badges.slots,Finset.image_union]
      change A.slots ∪ B.slots = _
      rw [a.slots,b.slots,Finset.union_idempotent]⟩

namespace Furnace
variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {sh : ℕ → S.QuakeShape} {r : Station I l sh}
variable [Serre.Available.{0}] {v : Viewport U}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {O : BoxOffice C r v}
variable {M : Manometer} {T : Guides} {d : ℕ} {H : Shelf} {vol : Volume}
  {rate : I → RateCard}
variable {m : ∀ i, Mill (g i).N Badge}
variable (f : Furnace (g := g) M T d H vol rate O m)
include f

lemma dominates {A B E Z}
    (e : Allowed H.inventory Z E)
    (cat : CatWords A B E) (lag : H.Lags B A) : BoxOffice.Dominates r U Z A E := by
  obtain ⟨_,_,_,_,_,s,_⟩ := f.in_sector e
  obtain ⟨t⟩ := s.broadcast
  intro j
  obtain ⟨b,h⟩ := t.fast _ e j
  obtain ⟨hb,slot⟩ := Badges.mem_atSlot.mp h.1
  refine ⟨b,h,?_⟩
  by_contra k
  obtain ⟨a,ha,eq,hba⟩ := lag b ((Finset.mem_union.mp (cat.eq.symm ▸ hb)).resolve_left k)
  have ne : a ≠ b := by rintro rfl; exact k ha
  have ae : a ∈ E := cat.eq ▸ Finset.mem_union_left _ ha
  exact (h.2 a (Badges.mem_atSlot.mpr ⟨ae,eq.symm.trans slot⟩) ne).asymm
    (f.faster (e.sub hb) (e.sub ae) eq hba)


lemma diverse {n : ℕ} {X Y : Fin n → Badges} {A} (bank : H.Bank A X Y) :
    BoxOffice.Diverse r U H.active.slots X := by
  intro k
  choose b h out using bank.privateMax k k.property
  refine ⟨b, fun {i j} eq => ?_, fun i => ⟨Badges.mem_atSlot.mpr ⟨(h i).1,(h i).2.1⟩,?_⟩⟩
  · by_contra ne
    exact out i j ne (eq.symm ▸ (h j).1)
  · intro a ha ne
    obtain ⟨a1,a2⟩ := Badges.mem_atSlot.mp ha
    have sub := (bank.left i).sub
    exact f.faster (sub a1) (sub (h i).1) (a2.trans (h i).2.1.symm) ((h i).2.2 a a1 a2 ne)

variable {R ε δ : ℝ}
variable (D : Scale M d T R ε δ)
include D

lemma trim (api : Hum.GiftAPI) {A B} (a : H.Multi A) (b : H.Multi B)
    (disj : Disjoint A B) (lag : H.Lags B A)
    (up : UpTo R (A ∪ B)) (fat : Fat δ B) :
    ∀ᶠ i in U.f, Slabs (g i).g
      (Fog (g i) (m i).b (rate i) A B ε (Scale.tol M d T R ε δ)) := by
  obtain ⟨t⟩ := tick f.width
  have cat : CatWords A B (A ∪ B) := ⟨disj,rfl⟩
  have a' := Allowed.multi a
  have c := multi a b
  have c' := Allowed.multi c
  obtain ⟨_,_,_,_,_,s,_⟩ := f.in_sector a'
  have got := s.carriage D api t rfl (fun _ : Unit => a) (fun _ => b) c
    (fun _ => cat) (fun _ _ => rfl) up (.inr ⟨rfl,fun _ => fat⟩)
    (.inl ⟨by simp,fun _ => f.dominates c' cat lag⟩)
  filter_upwards [got, t.pulse.years,
    s.rate_eq a' (Allowed.multi b) c' cat lag] with i hp yy eq
  obtain ⟨n,w⟩ := t.ticks i
  refine ⟨n,_, yy.1, w, ?_⟩
  intro E e S _ cost
  unfold Passage at hp
  rw [eq] at hp
  exact Parcel.pack_one (k := ⊥) hp ((rate i).unit_pos A) E e S
    (by rw [Palet.wr_bot, sup_bot_eq]; exact cost)

lemma bank (api : Hum.GiftAPI) {n : ℕ} (many : Scale.count M d T R ε δ ≤ n)
    {X Y : Fin n → Badges} {A} (h : H.Bank A X Y) (up : UpTo R A)
    {toll} (margin : toll = 0 ∧ (∀ j, Balanced (Y j)) ∨
      toll = Scale.tol M d T R ε δ ∧ (∀ j, Fat δ (Y j))) :
    ∀ᶠ i in U.f, Slabs (g i).g
      (Cloud (g i) (m i).b (rate i) A X Y ε toll) := by
  have np : 0 < n := (Nat.succ_pos _).trans_le many
  have : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  obtain ⟨t⟩ := tick f.width
  have a := Allowed.multi h.total
  obtain ⟨_,_,_,_,_,s,_⟩ := f.in_sector a
  have got := s.carriage D api t rfl h.left h.right h.total h.cat h.same up margin
    (.inr ⟨by
      rw [Fintype.card_fin]
      exact (Scale.count_ge _ _ _ _ _ _ s.peg_le).trans many,
      fun j => f.dominates a (h.cat j).symm (h.lags j),
      f.diverse h,
      fun j => f.year.mono fun _ v => v.valid.book.braid (h.cat j) a.sub⟩)
  filter_upwards [got,t.pulse.years,eventually_all.mpr (fun j =>
    s.rate_eq (Allowed.multi (h.right j)) (Allowed.multi (h.left j))
      a (h.cat j).symm (h.lags j))]
    with i hp yy eq
  obtain ⟨k,w⟩ := t.ticks i
  refine ⟨k,_,yy.1,w,?_⟩
  intro E e P _ cost
  have packed := hp E e P (fun j => by
    rw [Pi.bot_apply,Palet.wr_bot,sup_bot_eq]
    simp only [← eq j]; exact cost j)
  rw [Fintype.card_fin] at packed
  exact packed

end Furnace
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
