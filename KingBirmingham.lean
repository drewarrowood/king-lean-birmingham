/-
  A Valid Argument Is Not Yet a Just One — Lean companion
  Martin Luther King Jr. likeness, Hegel Table, 6 December 2026.
  Core Lean 4 only, no Mathlib.

  Lean checks that a conclusion follows from the premises we hand it.
  It does not check whether those premises are true, and it does not
  know what our words mean. The predicate names below are labels only.
-/

section Birmingham

variable {Law : Type}
variable (DegradesPersonality Unjust Segregation : Law → Prop)

/-- The letter's main step, laid out as Barbara.
    Premise 1: any law that degrades human personality is unjust.
    Premise 2: every segregation statute degrades human personality.
    Conclusion: every segregation statute is unjust. -/
theorem segregation_unjust
    (p1 : ∀ l, DegradesPersonality l → Unjust l)
    (p2 : ∀ l, Segregation l → DegradesPersonality l) :
    ∀ l, Segregation l → Unjust l :=
  fun l hs => p1 l (p2 l hs)

end Birmingham

/-- The same proof term proves an argument about numbers.
    Lean accepts the form; the meaning was never its business. -/
theorem same_form_numbers
    (p1 : ∀ n : Nat, n > 10 → n > 5)
    (p2 : ∀ n : Nat, n > 20 → n > 10) :
    ∀ n : Nat, n > 20 → n > 5 :=
  fun n h => p1 n (p2 n h)

/-! ### The hidden premise: openly, lovingly, accepting the penalty

A naive rule would say: if a law is unjust, breaking it is justified.
The letter says more: one who breaks an unjust law must do so openly,
lovingly, and with a willingness to accept the penalty. -/

structure Act where
  lawUnjust      : Bool
  openly         : Bool
  lovingly       : Bool
  acceptsPenalty : Bool

/-- The letter's condition, written out in full. -/
def Justified (a : Act) : Prop :=
  a.lawUnjust = true ∧ a.openly = true ∧ a.lovingly = true ∧ a.acceptsPenalty = true

/-- With all four conditions, the act meets the letter's standard. -/
theorem letter_standard (a : Act)
    (h1 : a.lawUnjust = true) (h2 : a.openly = true)
    (h3 : a.lovingly = true) (h4 : a.acceptsPenalty = true) :
    Justified a :=
  ⟨h1, h2, h3, h4⟩

/-- The naive rule is NOT a theorem: an unjust law broken in secret,
    with the penalty evaded, does not meet the standard. Lean proves the
    negation by one counterexample. -/
theorem naive_rule_fails :
    ¬ (∀ a : Act, a.lawUnjust = true → Justified a) := by
  intro h
  have := h ⟨true, false, false, false⟩ rfl
  exact absurd this.2.1 (by decide)


/-! ### The clergymen's argument is valid too

"A Call for Unity" (12 April 1963) urged that the cause "should be pressed
in the courts and in negotiations among local leaders, and not in the
streets." Laid out as a syllogism, its form is as sound as mine.
The quarrel is over the premises, and no kernel settles that. -/

theorem clergy_form {Action : Type} (InStreets ShouldBeDone : Action → Prop)
    (p1 : ∀ x, InStreets x → ¬ ShouldBeDone x)
    (demos : Action) (p2 : InStreets demos) :
    ¬ ShouldBeDone demos :=
  p1 demos p2

#print axioms segregation_unjust
#print axioms same_form_numbers
#print axioms letter_standard
#print axioms naive_rule_fails
#print axioms clergy_form
