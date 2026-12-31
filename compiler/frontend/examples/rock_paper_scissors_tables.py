"""Tables of the program rock_paper_scissors, made by the front end from its source (sha256 ae2be0264dbb9fe148820fb8f01e1ec0fcc19658900bd6e21765f728675a3c36)."""

NAME = 'rock_paper_scissors'
W = 3
TEMPLATE = 'automaton'
CLASSES = {1: ['letter_R', 'letter_P', 'letter_S', 'other'],
 2: ['letter_R', 'letter_P', 'letter_S', 'other'],
 3: ['letter_R', 'letter_P', 'letter_S', 'other']}
S = 4
START = 0
DELTA = {1: [{'letter_P': 0, 'letter_R': 0, 'letter_S': 0, 'other': 0},
     {'letter_P': 2, 'letter_R': 1, 'letter_S': 3, 'other': 0},
     {'letter_P': 1, 'letter_R': 3, 'letter_S': 2, 'other': 0},
     {'letter_P': 3, 'letter_R': 2, 'letter_S': 1, 'other': 0}],
 2: [{'letter_P': 0, 'letter_R': 0, 'letter_S': 0, 'other': 0},
     {'letter_P': 2, 'letter_R': 1, 'letter_S': 3, 'other': 0},
     {'letter_P': 0, 'letter_R': 0, 'letter_S': 0, 'other': 0},
     {'letter_P': 0, 'letter_R': 0, 'letter_S': 0, 'other': 0}],
 3: [{'letter_P': 0, 'letter_R': 0, 'letter_S': 0, 'other': 1},
     {'letter_P': 0, 'letter_R': 0, 'letter_S': 0, 'other': 0},
     {'letter_P': 0, 'letter_R': 0, 'letter_S': 0, 'other': 0},
     {'letter_P': 0, 'letter_R': 0, 'letter_S': 0, 'other': 0}]}
OUT = [None, 'no', 'letter_b', 'letter_a']
