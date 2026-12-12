module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SiteCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.HolomorphicAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.BitIdentity
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SiteGates
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Gate and sitewise cost API

See also PeriodRelations MatrixAction.Entrywise + cost engine. Credits apply.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology
open scoped BigOperators

section
variable {ι : Type} {b : ChargeScale ι} {X Y : Safe b.arch}
  {S : Safe b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)] [IsometricGates S]

namespace Voucher

def mint (x : S X) : Mint (Tube X) where
  pay := Voucher x
  one := ⟨.one,by simp⟩
  weaken a k := ⟨a.floats,a.le.trans k⟩
  mul a b := ⟨a.floats.mul b.floats, (a.floats.fare_mul b.floats x).trans (add_le_add a.le b.le)⟩
  inv a := ⟨a.floats.inv, (a.floats.fare_inv x).trans_le a.le⟩

variable {g h : Tube X} {x : S X} {p q : ℝ}

lemma one : Voucher x 1 0 := (mint x).one

lemma mul (a : Voucher x g p) (b : Voucher x h q) : Voucher x (g*h) (p+q) :=
  (mint x).mul a b

lemma inv (a : Voucher x g p) : Voucher x g⁻¹ p := (mint x).inv a

lemma mono (a : Voucher x g p) (e : p ≤ q) : Voucher x g q := (mint x).weaken a e

lemma pow (a : Voucher x g p) (n : ℕ) : Voucher x (g^n) (n*p) :=
  (mint x).pow a n

lemma wire (a : Voucher x g p) (e : ∀ i, X i ≃ Y i) :
    Voucher (run (AdmissibleGate.perm e) x) (Tube.rewire e g) p :=
  ⟨a.floats.wire e,(a.floats.fare_wire e x).trans_le a.le⟩

omit [IsometricGates S] in
lemma fixed (a : Voucher x g 0) : run (glide g) x = x :=
  (fare_zero ..).mp (a.le.antisymm (totalCharge_nonneg ..))

omit [IsometricGates S] in
lemma fixed_in (f : BoundedSurj g) (h : run (glide g) x = x) : Voucher x g 0 :=
  ⟨f,((fare_zero ..).mpr h).le⟩

lemma switch (a : Voucher x g p) (y : S X) : Voucher y g (p + 2 * dist x y) :=
  ⟨a.floats, (fare_le y x g).trans (add_le_add a.le (by rw [dist_comm]))⟩

end Voucher

variable {g : Tube X}

lemma fare_left (a : BoundedSurj g) (x : S X) (y : S Y) :
    fare (x ⊠ y) (g.par 1) = fare x g := by
  rw [fare, glide_par a .one, run_par, glide_one, run_id, dist_pack_right, fare]

lemma fare_right (a : BoundedSurj g) (y : S Y) (x : S X) :
    fare (y ⊠ x) (Tube.par 1 g) = fare x g := by
  rw [fare, glide_par .one a, run_par, glide_one, run_id, dist_pack_left, fare]

end

variable {F : ThermalInput} {n : ℕ} {X : Safe F.b.arch}
  {Q R : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
  [Fintype R] [DecidableEq R] [Nonempty R]
  {S : Safe F.b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)] [IsometricGates S]

local notation "Λ" => Lane F n X

lemma mail_block (g : Λ → ComplexGL Q) (i : F.ι) :
    mail g i = block (fun x => spread F n i (fun j => g ⟨i,x,j⟩)) := rfl

abbrev spotAir (g : Spot F n → ComplexGL Q) : Tube (F.page n Q) :=
  fun i => spread F n i (fun j => g ⟨i,j⟩)

lemma mail_spot (g : Spot F n → ComplexGL Q) :
    mail (fun z : Λ => g (spot z)) = Tube.par 1 (spotAir g) :=
  funext fun i => block_const (spotAir g i)

lemma mail_unconditional (g : F.ι → ComplexGL Q) :
    mail (fun z : Λ => g z.1) = Tube.par 1 (wind F n g) :=
  mail_spot (fun s => g s.1)

lemma mail_label (g : F.ι → Q → ComplexGL R) :
    mail (fun z : Lane F n (F.page n Q) => g z.1 (z.2.1 z.2.2)) =
      Tube.rewire (fun i => (rowZip _ Q R i).symm) (wind F n fun i => block (g i)) :=
  send_page F n g

lemma mail_wire (e : Q ≃ R) (g : Λ → ComplexGL Q) :
    mail (fun z => wire e (g z)) =
      Tube.rewire (fun i => Equiv.prodCongr (.refl _) (rowMap _ e i)) (mail g) := by
  funext i
  rw [Tube.rewire, mail_block, mail_block]
  simp_rw [spread_wire F n i e (fun j => g ⟨i,_,j⟩)]
  ext
  rw [wire_apply,block_apply,block_apply,wire_apply]
  rfl

def appendE (i : F.ι) :
    ((X ◇ F.page n Q) ◇ F.page n R) i ≃ (X ◇ F.page n (Q × R)) i :=
  (Equiv.prodAssoc ..).trans (Equiv.prodCongr (.refl _) (rowZip _ Q R i))

lemma mail_append (g : Λ → ComplexGL Q) :
    mail (fun z => (g z).kronecker (1 : ComplexGL R)) =
      Tube.rewire appendE ((mail g).par 1) := by
  funext i
  rw [Tube.rewire, Tube.par, mail_block, mail_block]
  ext ⟨x,p⟩ ⟨y,q⟩
  rw [wire_apply, kron_apply, block_apply,block_apply,
    spread_kron F n i _ (fun _ => (1 : ComplexGL R)), wire_apply, kron_apply,
    show spread F n i (fun _ => (1 : ComplexGL R)) = 1 from map_one _]
  change (if x = y then _ else _) = (if x = y then _ else _) * _
  rw [ite_mul,zero_mul]
  rfl

lemma float_mail_unitary {g : Λ → ComplexGL Q} (h : ∀ z, Uni (g z)) :
    BoundedSurj (mail g) := by
  apply floats_uni
  intro
  rw [mail_block]
  exact .block fun _ => uni_spread fun _ => h _

lemma float_mail_const (g : ComplexGL Q) : BoundedSurj (mail fun _ : Λ => g) := by
  rw [mail_unconditional (fun _ => g)]
  exact .par .one (floats_wind ..)

variable {g : Lane F n X → ComplexGL Q}

lemma extend_mail (hg : BoundedSurj (mail g)) :
    let k := mail (fun z => (g z).kronecker (1 : ComplexGL R))
    let e := assocG ⨟ (idG (A := X)) ⨷ F.zipG n Q R
    BoundedSurj k ∧ glide k = invG e ⨟ glide (mail g) ⨷ idG ⨟ e := by
  have e : assocG ⨟ (idG (A := X)) ⨷ F.zipG n Q R = AdmissibleGate.perm appendE := by
    hatch!
    intros; rfl
  dsimp only
  rw [mail_append,e,glide_wire _ (hg.par .one), glide_par hg .one,glide_one]
  exact ⟨(hg.par .one).wire _,rfl⟩

lemma redirect_mail (e : Q ≃ R) (hg : BoundedSurj (mail g)) :
    let k := mail (fun z => wire e (g z))
    let d := idG (A := X) ⨷ F.mapG n e
    BoundedSurj k ∧ glide k = invG d ⨟ glide (mail g) ⨟ d := by
  have u : idG (A := X) ⨷ F.mapG n e =
      AdmissibleGate.perm (fun i => Equiv.prodCongr (.refl _) (rowMap _ e i)) := by
    hatch!
    intros; rfl
  dsimp only
  rw [mail_wire, u, glide_wire _ hg]
  exact ⟨hg.wire _,rfl⟩

lemma fare_append (hg : BoundedSurj (mail g))
    (x : S X) (y : S (F.page n Q)) (z : S (F.page n R)) :
    fare (x ⊠ run (F.zipG n Q R) (y ⊠ z)) (mail fun i => (g i).kronecker 1) =
      fare (x ⊠ y) (mail g) := by
  have e : run (assocG ⨟ idG ⨷ F.zipG n Q R) ((x ⊠ y) ⊠ z) =
      x ⊠ run (F.zipG n Q R) (y ⊠ z) := by rw [run_seq, run_assoc, run_par, run_id]
  rw [← e, fare, (extend_mail hg).2]
  rw [run_seq, run_seq, run_inv, dist_run, run_par, run_id,dist_pack_right]
  rfl

lemma fare_redirect (e : Q ≃ R) (hg : BoundedSurj (mail g)) (x : S X) (y : S (F.page n Q)) :
    fare (x ⊠ run (F.mapG n e) y) (mail fun i => wire e (g i)) =
      fare (x ⊠ y) (mail g) := by
  have h : run (idG ⨷ F.mapG n e) (x ⊠ y) = x ⊠ run (F.mapG n e) y := by rw [run_par, run_id]
  rw [← h, fare, (redirect_mail e hg).2, run_seq, run_seq, run_inv, dist_run]
  rfl

namespace Paid

def mint (x : S X) (y : S (F.page n Q)) : Mint (Λ → ComplexGL Q) where
  pay := Paid x y
  one := by rw [Paid,map_one,zero_mul]; exact .one
  weaken h w := h.mono (mul_le_mul_of_nonneg_right w (F.unit_pos n).le)
  mul a b := by rw [Paid,map_mul,add_mul]; exact a.mul b
  inv a := by rw [Paid,map_inv]; exact a.inv

variable {x : S X} {y : S (F.page n Q)} {p q : ℝ} {h : Lane F n X → ComplexGL Q}

lemma enlarge (a : Paid x y g p) (w : p ≤ q) : Paid x y g q :=
  (mint x y).weaken a w

lemma from_eq (a : Paid x y g p) (e : ∀ i, h i = g i) (w : p ≤ q) : Paid x y h q :=
  (mint x y).of_eq a (funext e) w

lemma prod (a : Paid x y g p) (b : Paid x y h q) : Paid x y (g*h) (p+q) :=
  (mint x y).mul a b

omit [IsometricGates S] in
lemma moves (a : Paid x y g 0) : run (glide (mail g)) (x ⊠ y) = x ⊠ y := by
  rw [Paid, zero_mul] at a; exact a.fixed

omit [IsometricGates S] in
lemma free (f : BoundedSurj (mail g)) (k : run (glide (mail g)) (x ⊠ y) = x ⊠ y) :
    Paid x y g 0 := by
  rw [Paid, zero_mul]; exact .fixed_in f k

lemma uncond {k : Spot F n → ComplexGL Q}
    (a : Voucher y (spotAir k) (p * F.unit n)) : Paid x y (fun z => k (spot z)) p := by
  rw [Paid,mail_spot]
  exact ⟨.par .one a.floats, (fare_right a.floats x y).trans_le a.le⟩

lemma const {k : ComplexGL Q} (h : dist (run (ride F n k) y) y ≤ p * F.unit n) :
    Paid x y (fun _ => k) p :=
  uncond (k := fun _ => k) ⟨floats_wind F n k,h⟩

lemma append (a : Paid x y g p) (z : S (F.page n R)) :
    Paid x (run (F.zipG n Q R) (y ⊠ z)) (fun i => (g i).kronecker 1) p :=
  ⟨(extend_mail a.floats).1,(fare_append a.floats x y z).trans_le a.le⟩

lemma drop (f : BoundedSurj (mail g)) {z : S (F.page n R)}
    (a : Paid x (run (F.zipG n Q R) (y ⊠ z)) (fun i => (g i).kronecker 1) p) :
    Paid x y g p :=
  ⟨f,(fare_append f x y z).symm.trans_le a.le⟩

lemma redirect (a : Paid x y g p) (e : Q ≃ R) :
    Paid x (run (F.mapG n e) y) (fun i => wire e (g i)) p :=
  ⟨(redirect_mail e a.floats).1,(fare_redirect e a.floats x y).trans_le a.le⟩

lemma prepend (a : Paid x y g p) (z : S (F.page n R)) :
    Paid x (run (F.zipG n R Q) (z ⊠ y))
      (fun i => (1 : ComplexGL R).kronecker (g i)) p := by
  let e := Equiv.prodComm Q R
  have e1 : F.zipG n Q R ⨟ F.mapG n e = swapG ⨟ F.zipG n R Q := by
    hatch!
    intros; rfl
  rw [← run_swap, ← run_seq, ← e1, run_seq]
  refine ((a.append z).redirect e).from_eq (fun i => ?_) le_rfl
  ext
  rw [wire_apply,kron_apply,kron_apply,mul_comm]
  rfl

end Paid

open Shear

lemma float_additive {d : ℝ} {a b : Λ → ℝ} {f : Λ → ℂ} (s : Split d a b f)
    {i j : Q} (h : i ≠ j) : BoundedSurj (mail fun z => additive h (f z)) := by
  let r : Λ → ComplexGL Q := fun _ => additive h (d : ℂ)
  have hr : BoundedSurj (mail r) := float_mail_const _
  have half (a : Λ → ℝ) : BoundedSurj (mail fun z => additive h (rot (a z)*d)) := by
    let phase z : Q → ℂˣ := fun k =>
      if k = i then Units.mk0 (rot (a z)) (Complex.exp_ne_zero _) else 1
    let g z := diag (phase z)
    have hg : BoundedSurj (mail g) := float_mail_unitary fun _ =>
      .diag (by intro k; unfold phase; split <;> simp [rot])
    rw [show (fun z => additive h (rot (a z)*d)) = g * r * g⁻¹ from ?_,
      map_mul, map_mul, map_inv]
    · exact (hg.mul hr).mul hg.inv
    funext z
    simp [g,r,diag_additive,phase,h.symm]
    rfl
  have w := (half a).mul (half b)
  rw [← map_mul] at w
  rwa [show (fun z => additive h (f z)) = (fun z => additive h (rot (a z)*d)) *
    (fun z => additive h (rot (b z)*d)) by funext z; rw [Pi.mul_apply,s z,add_mul,additive_add]]

lemma float_shear {d : ℝ} (hd : 0 < d) {f : Λ → ℂ} (hf : ∀ z, ‖f z‖ ≤ d)
    {i j : Q} (h : i ≠ j) : BoundedSurj (mail fun z => additive h (f z)) := by
  obtain ⟨_,_,s⟩ := splits hd hf
  exact float_additive s h

lemma bit_pay {η p q : ℝ} {x : S X} {hot cold : S (F.page n Bit)}
    (hv : ∀ r : OffDiagonal,
      let t := run (F.zipG n Quart Bit) (run (F.zipG n Bit Bit) (hot ⊠ hot) ⊠ cold)
      dist (run (ride F n (additive r.ne η)) t) t ≤ q * F.unit n)
    {a b : Λ → ℝ} (ha : Paid x cold (fun z => diag (tick 0 (a z))) p)
    (hb : Paid x cold (fun z => diag (tick 0 (b z))) p)
    {f : Λ → ℂ} (s : Split (η*η) a b f) {i j} (h : i ≠ j) :
    Paid x hot (fun z => additive h (f z)) (24*q+32*p) := by
  let pair := run (F.zipG n Bit Bit) (hot ⊠ hot)
  let t := run (F.zipG n Quart Bit) (pair ⊠ cold)
  have w := float_additive s h
  apply Paid.drop (z := hot) w
  apply Paid.drop (z := cold) (extend_mail w).1
  exact (Paid.mint x t).joint s (p := p) (ha.prepend pair) (hb.prepend pair)
    (q := q) (fun r => Paid.const (hv r)) h

variable {x : S X} {ghost : S (F.page n Q)} {hot : S (F.page n Bit)}

lemma pair_pay
    (free : ∀ g : ComplexGL (Q × Bit), Uni g → Paid x (run (F.zipG n Q Bit) (ghost ⊠ hot)) (fun _ => g) 0)
    {f : Λ → ℂ} {d p : ℝ} (hd : 0 < d) (hf : ∀ z, ‖f z‖ ≤ d)
    (half : Paid x hot (fun z => additive (show (0 : Bit) ≠ 1 by decide) (f z / 2)) p)
    {i j} (h : i ≠ j) :
    Paid x ghost (fun z => additive h (f z)) (2*p) :=
  Paid.drop (z := hot) (float_shear hd hf h)
    ((Paid.mint x _).paired free (half.prepend ghost) h)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
