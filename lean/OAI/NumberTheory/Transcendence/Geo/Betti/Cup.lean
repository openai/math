module

public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Alexander

/-!
# Cup product

The Alexander–Whitney cup product on (unnormalized) simplicial and
singular cochains: evaluate on front and back faces in that order.
`SS.cup K p`, `Betti.cup X p` are `Cx.Pairing`s given a bi-additive
map of coefficients. `cupMul` uses multiplication. `cupH` for
singular cohomology with commutative ring coefficients.

With a ring this gives a DGA structure; see elsewhere for graded
commutativity up to homotopy.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

open SC (front back)

variable {A B C D E F : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
  {i j k ij jk l : ℤ} {a b c n : ℕ}
  {R S : Type} {T : Type*} [Ring T]

lemma altSum_eq_alt {M : Type*} [AddCommGroup M] (f : Fin n → M) :
    altSum f = Cx.Semi.alt f := (Cx.Semi.alt_eq f).symm

namespace SS

variable {K L : SSet.{0}}

lemma cast_or_zero (x : (cochain A K).E i) :
    (∃ a : ℕ, (a : ℤ) = i) ∨ x = 0 := by
  cases i with
  | ofNat a => exact .inl ⟨a,rfl⟩
  | negSucc => exact .inr (Subsingleton.elim ..)

variable (p : A →+ B →+ C)

/-- Product in two degrees. -/
def cupRaw (h : i+j=k) :
    (cochain A K).E i →+ (cochain B K).E j →+ (cochain C K).E k := by
  subst k
  cases i with
  | ofNat a =>
    cases j with
    | ofNat b =>
      let h : a+b=a+b := rfl
      exact Cx.biAdd (fun x y => (eval (a+b) (by rfl)).symm fun s =>
        p (eval a (by rfl) x (K.map (front h).op s)) (eval b (by rfl) y (K.map (back h).op s)))
        (by intros; rw [← map_add]; congr 1; ext; simp)
        (by intros; rw [← map_add]; congr 1; ext; simp)
    | negSucc => exact 0
  | negSucc => exact 0

lemma eval_cupRaw (h : i+j=k) (ha : (a : ℤ) = i) (hb : (b : ℤ) = j) (hn : a+b=n)
    (x : (cochain A K).E i) (y : (cochain B K).E j) (s : K _⦋n⦌) :
    eval n (by omega) (cupRaw p h x y) s =
      p (eval a ha x (K.map (front hn).op s)) (eval b hb y (K.map (back hn).op s)) := by
  subst_vars
  rfl

lemma map_op_map_op (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋n⦌) (s : K _⦋n⦌) :
    K.map f.op (K.map g.op s) = K.map (f ≫ g).op s := by simp

variable (K)

/-- The Alexander–Whitney cup product. -/
def cup : Cx.Pairing (cochain A K) (cochain B K) (cochain C K) where
  f := cupRaw p
  leibniz {i j k i' j' k'} h hi hj hk x y := by
    rcases cast_or_zero x with ⟨a,ha⟩ | rfl
    swap; · simp
    rcases cast_or_zero y with ⟨b,hb⟩ | rfl
    swap; · simp
    let u : a+b=a+b := rfl
    have u₁ : a+1+b=a+b+1 := by omega
    have u₂ : a+(b+1)=a+b+1 := by omega
    apply SS.ext (a+b+1) (by omega)
    intro s
    rw [eval_d, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply,
      eval_cupRaw p _ (by omega) hb u₁, eval_cupRaw p _ ha (by omega) u₂,
      eval_d, eval_d]
    simp only [eval_cupRaw p h ha hb u, altSum_eq_alt, Cx.Semi.map_alt, Cx.Semi.alt_apply,
      SimplicialObject.δ, map_op_map_op]
    rw [← congrArg Cx.sign ha]
    exact SC.alt_aw u u₁ u₂ (fun f g =>
      p (eval a ha x (K.map f.op s)) (eval b hb y (K.map g.op s)))

variable {K}

lemma eval_cup (h : i+j=k) (ha : (a : ℤ) = i) (hb : (b : ℤ) = j) (hn : a+b=n)
    (x : (cochain A K).E i) (y : (cochain B K).E j) (s : K _⦋n⦌) :
    eval n (by omega) ((cup K p).f h x y) s =
      p (eval a ha x (K.map (front hn).op s)) (eval b hb y (K.map (back hn).op s)) :=
  eval_cupRaw ..

/-! ### Naturality -/

lemma cup_pull (f : L ⟶ K) :
    (cup K p).Maps (cup L p) (pull A f) (pull B f) (pull C f) := by
  intro i j k h x y
  rcases cast_or_zero x with ⟨a,ha⟩ | rfl
  swap; · simp
  rcases cast_or_zero y with ⟨b,hb⟩ | rfl
  swap; · simp
  apply SS.ext (a+b) (by omega)
  intro s
  simp only [eval_pull, eval_cup p h ha hb rfl]
  rw [f.naturality_apply, f.naturality_apply]

variable (K)

lemma cup_post (q : D →+ E →+ F) (f : A →+ D) (g : B →+ E) (t : C →+ F)
    (hp : ∀ a b, t (p a b) = q (f a) (g b)) :
    (cup K p).Maps (cup K q) (post K f) (post K g) (post K t) := by
  intro i j k h x y
  rcases cast_or_zero x with ⟨a,ha⟩ | rfl
  swap; · simp
  rcases cast_or_zero y with ⟨b,hb⟩ | rfl
  swap; · simp
  apply SS.ext (a+b) (by omega)
  intro s
  rw [eval_post, eval_cup p h ha hb rfl, eval_cup q h ha hb rfl, eval_post, eval_post, hp]

variable (T) in
lemma cup_leftLinear [Module T A] [Module T C]
    (hp : ∀ (r : T) a b, p (r • a) b = r • p a b) :
    (cup K p).LeftLinear T := by
  intro i j k h r x y
  exact (cup_post K p p (DistribSMul.toAddMonoidHom A r) (AddMonoidHom.id B)
    (DistribSMul.toAddMonoidHom C r) (fun _ _ => (hp r _ _).symm) h x y).symm

variable (T) in
lemma cup_rightLinear [Module T B] [Module T C]
    (hp : ∀ (r : T) a b, p a (r • b) = r • p a b) :
    (cup K p).RightLinear T := by
  intro i j k h r x y
  exact (cup_post K p p (AddMonoidHom.id A) (DistribSMul.toAddMonoidHom B r)
    (DistribSMul.toAddMonoidHom C r) (fun _ _ => (hp r _ _).symm) h x y).symm

/-! ### Associativity and units -/

lemma cup_assoc (q : C →+ D →+ E) (r : B →+ D →+ F) (t : A →+ F →+ E)
    (hp : ∀ x y z, q (p x y) z = t x (r y z)) :
    (cup K p).Assoc (cup K q) (cup K r) (cup K t) := by
  intro i j k ij jk l h g e x y z
  rcases cast_or_zero x with ⟨a,ha⟩ | rfl
  swap; · simp
  rcases cast_or_zero y with ⟨b,hb⟩ | rfl
  swap; · simp
  rcases cast_or_zero z with ⟨c,hc⟩ | rfl
  swap; · simp
  have hab : ((a+b : ℕ) : ℤ) = ij := by omega
  have hbc : ((b+c : ℕ) : ℤ) = jk := by omega
  apply SS.ext (a+b+c) (by omega)
  intro s
  rw [eval_cup _ _ hab hc rfl, eval_cup _ _ ha hb rfl, hp,
    eval_cup _ _ ha hbc (by omega), eval_cup _ _ hb hc rfl]
  simp only [map_op_map_op, ← SC.incl_front, ← SC.incl_back, ← Cx.Semi.incl_comp,
    Cx.Semi.front_front (b := b) (c := c) rfl rfl rfl,
    Cx.Semi.back_front (b := b) (c := c) rfl rfl rfl,
    Cx.Semi.back_back (b := b) (c := c) rfl (Nat.add_assoc a b c).symm rfl]

variable {K}

lemma cup_aug_left (a : A) (y : (cochain B K).E i) :
    (cup K p).f (zero_add i) (aug K a) y = (post K (p a)).f i y := by
  rcases cast_or_zero y with ⟨b,hb⟩ | rfl
  swap; · simp
  apply SS.ext b hb
  intro s
  rw [eval_cup _ _ (by rfl) hb (Nat.zero_add b), eval_aug, SC.back_begin,
    eval_post, op_id, K.map_id]; rfl

lemma cup_aug_right (x : (cochain A K).E i) (b : B) :
    (cup K p).f (add_zero i) x (aug K b) = (post K (p.flip b)).f i x := by
  rcases cast_or_zero x with ⟨a,ha⟩ | rfl
  swap; · simp
  apply SS.ext a ha
  intro s
  rw [eval_cup _ _ ha (by rfl) (Nat.add_zero a), eval_aug, SC.front_end,
    eval_post, op_id, K.map_id]; rfl

@[simp] lemma cup_aug_aug (a : A) (b : B) :
    (cup K p).f (add_zero 0) (aug K a) (aug K b) = aug K (p a b) := by
  rw [cup_aug_left]; rfl

/-! ### Multiplication -/

/-- Cup product for ring coefficients. -/
abbrev cupMul (K : SSet.{0}) (R : Type) [Ring R] :=
  cup K (AddMonoidHom.mul : R →+ R →+ R)

lemma cupMul_dga [Ring R] : (cupMul K R).DGA (aug K 1) where
  assoc := cup_assoc _ _ _ _ _ mul_assoc
  cycle_one := cycle_aug 1
  one_mul x := by
    rw [cupMul, cup_aug_left, show AddMonoidHom.mul (1 : R) = AddMonoidHom.id R from
      AddMonoidHom.ext (one_mul ·)]
    rfl
  mul_one x := by
    rw [cupMul, cup_aug_right, show AddMonoidHom.mul.flip (1 : R) = AddMonoidHom.id R from
      AddMonoidHom.ext (mul_one ·)]
    rfl

lemma cupMul_bilinear [CommRing R] : (cupMul K R).Bilinear R :=
  ⟨cup_leftLinear _ _ _ mul_assoc, cup_rightLinear _ _ _ (fun _ _ _ => mul_left_comm ..)⟩

lemma cupMul_post [Ring R] [Ring S] (f : R →+* S) :
    (cupMul K R).Maps (cupMul K S) (post K f.toAddMonoidHom)
      (post K f.toAddMonoidHom) (post K f.toAddMonoidHom) :=
  cup_post K _ _ _ _ _ (map_mul f)

end SS

/-! ## Singular cochains -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev cup (X : Type) [TopologicalSpace X] (p : A →+ B →+ C) :
    Cx.Pairing (cochain A X) (cochain B X) (cochain C X) :=
  SS.cup (sing X) p

variable (p : A →+ B →+ C)

lemma eval_cup (h : i+j=k) (ha : (a : ℤ) = i) (hb : (b : ℤ) = j) (hn : a+b=n)
    (x : (cochain A X).E i) (y : (cochain B X).E j) (s : C(simplex n, X)) :
    eval n (by omega) ((cup X p).f h x y) s =
      p (eval a ha x (s.comp (simplexMap (front hn))))
        (eval b hb y (s.comp (simplexMap (back hn)))) :=
  SS.eval_cup (K := sing X) p h ha hb hn x y s

lemma cup_pull (f : C(X, Y)) :
    (cup Y p).Maps (cup X p) (pull A f) (pull B f) (pull C f) :=
  SS.cup_pull p (singMap f)

lemma cup_post (q : D →+ E →+ F) (f : A →+ D) (g : B →+ E) (t : C →+ F)
    (hp : ∀ a b, t (p a b) = q (f a) (g b)) :
    (cup X p).Maps (cup X q) (post X f) (post X g) (post X t) :=
  SS.cup_post _ p q f g t hp

lemma cup_assoc (q : C →+ D →+ E) (r : B →+ D →+ F) (t : A →+ F →+ E)
    (hp : ∀ x y z, q (p x y) z = t x (r y z)) :
    (cup X p).Assoc (cup X q) (cup X r) (cup X t) :=
  SS.cup_assoc _ p q r t hp

lemma cup_constClass_left (a : A) (y : cohom B X i) :
    (cup X p).H (zero_add i) (constClass X a) y = (post X (p a)).H i y := by
  obtain ⟨y,hy,rfl⟩ := Cx.cl_surj y
  rw [← cl_aug, Cx.Pairing.H_cl _ _ (cycle_aug _) hy, Cx.Hom.H_cl _ hy]
  exact congrArg _ (SS.cup_aug_left p a y)

lemma cup_constClass_right (x : cohom A X i) (b : B) :
    (cup X p).H (add_zero i) x (constClass X b) = (post X (p.flip b)).H i x := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [← cl_aug, Cx.Pairing.H_cl _ _ hx (cycle_aug _), Cx.Hom.H_cl _ hx]
  exact congrArg _ (SS.cup_aug_right p x b)

abbrev cupMul (X : Type) [TopologicalSpace X] (R : Type) [Ring R] :=
  cup X (AddMonoidHom.mul : R →+ R →+ R)

lemma cupMul_dga [Ring R] : (cupMul X R).DGA (aug X 1) := SS.cupMul_dga

lemma cupMul_bilinear [CommRing R] : (cupMul X R).Bilinear R := SS.cupMul_bilinear

/-! ## The product on singular cohomology -/

section
variable [CommRing R] [CommRing S]

/-- Cup product, in linear-map form. -/
def cupH (h : i+j=k) : cohom R X i →ₗ[R] cohom R X j →ₗ[R] cohom R X k :=
  (cupMul X R).HLinear cupMul_bilinear h

lemma cupH_apply (h : i+j=k) (x : cohom R X i) (y : cohom R X j) :
    cupH h x y = (cupMul X R).H h x y := rfl

@[simp] lemma cupH_cl (h : i+j=k) {x : (cochain R X).E i} {y : (cochain R X).E j}
    (hx : (cochain R X).Cycle x) (hy : (cochain R X).Cycle y) :
    cupH h ((cochain R X).cl x) ((cochain R X).cl y) =
      (cochain R X).cl ((cupMul X R).f h x y) :=
  (cupMul X R).H_cl h hx hy

lemma cupH_assoc (h : i+j=ij) (g : j+k=jk) (e : ij+k=l)
    (x : cohom R X i) (y : cohom R X j) (z : cohom R X k) :
    cupH e (cupH h x y) z = cupH (by omega) x (cupH g y z) :=
  cupMul_dga.assoc.H h g e x y z

@[simp] lemma pullH_cupH (f : C(X, Y)) (h : i+j=k) (x : cohom R Y i) (y : cohom R Y j) :
    pullH R f k (cupH h x y) = cupH h (pullH R f i x) (pullH R f j y) := by
  exact (cup_pull (AddMonoidHom.mul : R →+ R →+ R) f).H h x y

lemma post_cupH (f : R →+* S) (h : i+j=k) (x : cohom R X i) (y : cohom R X j) :
    (post X f.toAddMonoidHom).H k (cupH h x y) =
      cupH h ((post X f.toAddMonoidHom).H i x) ((post X f.toAddMonoidHom).H j y) :=
  (SS.cupMul_post (K := sing X) f).H h x y

lemma one_cupH (x : cohom R X i) :
    cupH (zero_add i) (constClass X 1) x = x := by
  rw [cupH_apply, ← cl_aug, cupMul_dga.H_one_mul]

lemma cupH_one (x : cohom R X i) :
    cupH (add_zero i) x (constClass X 1) = x := by
  rw [cupH_apply, ← cl_aug, cupMul_dga.H_mul_one]

@[simp] lemma constClass_cupH (a : R) (x : cohom R X i) :
    cupH (zero_add i) (constClass X a) x = a • x := by
  rw [show constClass X a = a • constClass X 1 by simp [← constClass_smul],
    map_smul, LinearMap.smul_apply, one_cupH]

@[simp] lemma cupH_constClass (x : cohom R X i) (a : R) :
    cupH (add_zero i) x (constClass X a) = a • x := by
  rw [show constClass X a = a • constClass X 1 by simp [← constClass_smul],
    map_smul, cupH_one]

end

/-! ## Diagram cup products -/

variable {I : Type*} [Category* I]

namespace SS

/-- Cup product on a diagram of simplicial sets. -/
def viaCup (K : I ⥤ SSet.{0}) (p : A →+ B →+ C) :
    Cx.PairingF (via K A) (via K B) (via K C) where
  app i := cup (K.obj i.unop) p
  naturality _ := cup_pull ..

variable (K : I ⥤ SSet.{0})

@[simp] lemma viaCup_app (e : Iᵒᵖ) : (viaCup K p).app e = cup (K.obj e.unop) p := rfl

lemma viaCup_post (q : D →+ E →+ F) (f : A →+ D) (g : B →+ E) (t : C →+ F)
    (hp : ∀ a b, t (p a b) = q (f a) (g b)) :
    (viaCup K p).Maps (viaCup K q) (viaPost K f) (viaPost K g) (viaPost K t) :=
  fun _ => cup_post _ p q f g t hp

lemma viaCup_bilinear [CommRing R] :
    (viaCup K (AddMonoidHom.mul : R →+ R →+ R)).Bilinear R :=
  fun _ => cupMul_bilinear

variable {K}

lemma viaCup_pull {L : I ⥤ SSet.{0}} (f : K ⟶ L) :
    (viaCup L p).Maps (viaCup K p) (viaPull A f) (viaPull B f) (viaPull C f) :=
  fun e => cup_pull p (f.app e.unop)

end SS

abbrev viaCup (K : I ⥤ TopCat.{0}) (p : A →+ B →+ C) :
    Cx.PairingF (via K A) (via K B) (via K C) :=
  SS.viaCup (singDiagram K) p

variable (K : I ⥤ TopCat.{0})

lemma viaCup_app (e : Iᵒᵖ) : (viaCup K p).app e = cup (K.obj e.unop) p := rfl

lemma viaCup_post (q : D →+ E →+ F) (f : A →+ D) (g : B →+ E) (t : C →+ F)
    (hp : ∀ a b, t (p a b) = q (f a) (g b)) :
    (viaCup K p).Maps (viaCup K q) (viaPost K f) (viaPost K g) (viaPost K t) :=
  SS.viaCup_post p _ q f g t hp

lemma viaCup_bilinear [CommRing R] :
    (viaCup K (AddMonoidHom.mul : R →+ R →+ R)).Bilinear R :=
  SS.viaCup_bilinear _

variable {K}

lemma viaCup_pull {L : I ⥤ TopCat.{0}} (f : K ⟶ L) :
    (viaCup L p).Maps (viaCup K p) (viaPull A f) (viaPull B f) (viaPull C f) :=
  SS.viaCup_pull p (singDiagramMap f)

end OAI.NumberTheory.Transcendence.Betti
